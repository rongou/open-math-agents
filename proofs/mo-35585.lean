-- Credit: @dynamicwebpaige
import OMAStatements.S_mo_35585

open scoped Topology
open Filter Set Metric

namespace OMA_mo_35585

private abbrev L2 := lp (fun _ : ℕ => ℝ) 2

private lemma two_toReal : ((2 : ENNReal).toReal) = (2 : ℝ) := by norm_num

private lemma summable_sq (x : L2) : Summable (fun n : ℕ => (x n) ^ 2) := by
  have h := (lp.memℓp x).summable (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)
  rw [two_toReal] at h
  refine h.congr (fun n => ?_)
  rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]

private lemma norm_sq_eq_tsum (x : L2) : ‖x‖ ^ 2 = ∑' n : ℕ, (x n) ^ 2 := by
  have h := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal) x
  rw [two_toReal] at h
  calc
    ‖x‖ ^ 2 = ‖x‖ ^ (2 : ℝ) := (Real.rpow_two ‖x‖).symm
    _ = ∑' n : ℕ, ‖x n‖ ^ (2 : ℝ) := h
    _ = ∑' n : ℕ, (x n) ^ 2 := by
      congr 1
      ext n
      rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]

private lemma memℓp_of_summable_sq {a : ℕ → ℝ} (ha : Summable (fun n => (a n) ^ 2)) :
    Memℓp a 2 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal), two_toReal]
  refine ha.congr (fun n => ?_)
  rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]

private noncomputable def mkL2 (a : ℕ → ℝ) (ha : Summable (fun n => (a n) ^ 2)) : L2 :=
  ⟨a, memℓp_of_summable_sq ha⟩

private lemma tsum_zero_add {f : ℕ → ℝ} (hf : Summable f) :
    ∑' n : ℕ, f n = f 0 + ∑' n : ℕ, f (n + 1) := by
  have hf1 : Summable (fun n : ℕ => f (n + 1)) := (summable_nat_add_iff 1).mpr hf
  have hshift : Tendsto (fun N : ℕ => N + 1) atTop atTop :=
    tendsto_atTop_atTop.mpr (fun b => ⟨b, fun m hm => by omega⟩)
  have h1 : Tendsto (fun N => ∑ n ∈ Finset.range (N + 1), f n) atTop (nhds (∑' n, f n)) :=
    hf.hasSum.tendsto_sum_nat.comp hshift
  have h2 : Tendsto (fun N => f 0 + ∑ n ∈ Finset.range N, f (n + 1)) atTop
      (nhds (f 0 + ∑' n, f (n + 1))) :=
    tendsto_const_nhds.add hf1.hasSum.tendsto_sum_nat
  have heq : (fun N => ∑ n ∈ Finset.range (N + 1), f n) =
      fun N => f 0 + ∑ n ∈ Finset.range N, f (n + 1) := by
    ext N
    rw [Finset.sum_range_succ', add_comm]
  rw [heq] at h1
  exact tendsto_nhds_unique h1 h2

private noncomputable def eL2 (n : ℕ) (r : ℝ) : L2 :=
  lp.single (E := fun _ : ℕ => ℝ) 2 n r

private lemma eL2_apply_self (n : ℕ) (r : ℝ) : eL2 n r n = r := by
  simp [eL2, lp.single_apply]

private lemma eL2_apply_ne {n m : ℕ} (h : m ≠ n) (r : ℝ) : eL2 n r m = 0 := by
  simp [eL2, lp.single_apply, h]

private lemma norm_eL2 (n : ℕ) (r : ℝ) : ‖eL2 n r‖ = |r| := by
  have hsq : ‖eL2 n r‖ ^ 2 = |r| ^ 2 := by
    rw [norm_sq_eq_tsum, tsum_eq_single n (fun m hm => by rw [eL2_apply_ne hm]; simp),
      eL2_apply_self, sq_abs]
  nlinarith [norm_nonneg (eL2 n r), abs_nonneg r]

private lemma continuous_eval_L2 (n : ℕ) : Continuous (fun x : L2 => x n) := by
  refine continuous_iff_continuousAt.mpr (fun x => ?_)
  rw [Metric.continuousAt_iff]
  intro ε hε
  refine ⟨ε, hε, fun y hy => ?_⟩
  rw [dist_eq_norm] at hy ⊢
  have hle := lp.norm_apply_le_norm (by norm_num : (2 : ENNReal) ≠ 0) (y - x) n
  have hsub : (y - x) n = y n - x n := rfl
  rw [hsub] at hle
  exact lt_of_le_of_lt hle hy

private def S : Set ℝ := insert (0 : ℝ) (Set.range (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1)))

private lemma zero_mem_S : (0 : ℝ) ∈ S := Set.mem_insert _ _

private lemma inv_succ_mem_S (k : ℕ) : (1 : ℝ) / ((k : ℝ) + 1) ∈ S :=
  Set.mem_insert_of_mem _ ⟨k, rfl⟩

private lemma nonneg_of_mem_S {r : ℝ} (hr : r ∈ S) : 0 ≤ r := by
  rcases hr with rfl | ⟨k, rfl⟩
  · exact le_rfl
  · positivity

private lemma isClosed_S : IsClosed S := by
  have htend : Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1)) atTop (nhds 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  exact htend.isCompact_insert_range.isClosed

private lemma isTotallyDisconnected_S : IsTotallyDisconnected S := by
  intro t htS ht a ha b hb
  have hlt_false : ∀ {x y : ℝ}, x ∈ t → y ∈ t → x < y → False := by
    intro x y hx hy hlt
    have hx0 : 0 ≤ x := nonneg_of_mem_S (htS hx)
    have hypos : 0 < y := lt_of_le_of_lt hx0 hlt
    rcases htS hy with rfl | ⟨k, hky⟩
    · exact lt_irrefl 0 hypos
    dsimp only at hky
    have hx_le : x ≤ 1 / ((k : ℝ) + 2) := by
      rcases htS hx with rfl | ⟨j, hjx⟩
      · positivity
      · dsimp only at hjx
        have hlt' : (1 : ℝ) / ((j : ℝ) + 1) < 1 / ((k : ℝ) + 1) := by rwa [hjx, hky]
        have hkj : (k : ℝ) + 1 < (j : ℝ) + 1 := by
          have hposj : (0 : ℝ) < (j : ℝ) + 1 := by positivity
          have hposk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
          rw [div_lt_div_iff₀ hposj hposk] at hlt'
          linarith
        have hkj_nat : k < j := by exact_mod_cast (by linarith : (k : ℝ) < (j : ℝ))
        have hle_nat : k + 2 ≤ j + 1 := by omega
        have hle_real : (k : ℝ) + 2 ≤ (j : ℝ) + 1 := by exact_mod_cast hle_nat
        rw [← hjx]
        exact one_div_le_one_div_of_le (by positivity) hle_real
    set c : ℝ := (1 / ((k : ℝ) + 2) + 1 / ((k : ℝ) + 1)) / 2
    have h1 : 1 / ((k : ℝ) + 2) < 1 / ((k : ℝ) + 1) :=
      one_div_lt_one_div_of_lt (by positivity) (by linarith)
    have hc1 : 1 / ((k : ℝ) + 2) < c := by dsimp [c]; linarith
    have hc2 : c < 1 / ((k : ℝ) + 1) := by dsimp [c]; linarith
    have hc_mem : c ∈ t := ht.Icc_subset hx hy ⟨le_trans hx_le hc1.le, by rw [← hky]; exact hc2.le⟩
    have hc_pos : 0 < c := lt_trans (by positivity) hc1
    rcases htS hc_mem with hc0 | ⟨m, hmc⟩
    · linarith
    · dsimp only at hmc
      have hm1 : (k : ℝ) + 1 < (m : ℝ) + 1 := by
        have h2 : (1 : ℝ) / ((m : ℝ) + 1) < 1 / ((k : ℝ) + 1) := by rwa [hmc]
        rw [div_lt_div_iff₀ (by positivity) (by positivity)] at h2
        linarith
      have hm2 : (m : ℝ) + 1 < (k : ℝ) + 2 := by
        have h2 : (1 : ℝ) / ((k : ℝ) + 2) < 1 / ((m : ℝ) + 1) := by rwa [hmc]
        rw [div_lt_div_iff₀ (by positivity) (by positivity)] at h2
        linarith
      have hnat1 : k + 1 < m + 1 := by exact_mod_cast hm1
      have hnat2 : m + 1 < k + 2 := by exact_mod_cast hm2
      omega
  rcases lt_trichotomy a b with h | h | h
  · exact (hlt_false ha hb h).elim
  · exact h
  · exact (hlt_false hb ha h).elim

private def Ec : Set L2 := { x : L2 | ∀ n : ℕ, x n ∈ S }

private lemma zero_mem_Ec : (0 : L2) ∈ Ec := fun _ => zero_mem_S

private lemma isClosed_Ec : IsClosed Ec := by
  have h : Ec = ⋂ n : ℕ, (fun x : L2 => x n) ⁻¹' S := by
    ext x
    simp [Ec]
  rw [h]
  exact isClosed_iInter (fun n => isClosed_S.preimage (continuous_eval_L2 n))

private lemma isTotallyDisconnected_Ec : IsTotallyDisconnected Ec := by
  intro t htEc ht x hx y hy
  ext n
  have himg : IsPreconnected ((fun z : L2 => z n) '' t) :=
    ht.image (fun z : L2 => z n) (continuous_eval_L2 n).continuousOn
  have hsub : (fun z : L2 => z n) '' t ⊆ S := by
    rintro _ ⟨z, hz, rfl⟩
    exact htEc hz n
  exact isTotallyDisconnected_S _ hsub himg ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩

private noncomputable def truncL2 (x : L2) (N : ℕ) : L2 :=
  ∑ j ∈ Finset.range N, eL2 j (x j)

private lemma truncL2_apply (x : L2) (N m : ℕ) :
    truncL2 x N m = if m < N then x m else 0 := by
  induction N with
  | zero =>
    change (0 : L2) m = if m < 0 then x m else 0
    simp
  | succ N ih =>
    have hstep : truncL2 x (N + 1) = truncL2 x N + eL2 N (x N) := by
      dsimp [truncL2]
      exact Finset.sum_range_succ _ N
    rw [hstep]
    change truncL2 x N m + eL2 N (x N) m = if m < N + 1 then x m else 0
    rw [ih]
    by_cases hm : m < N
    · have hne : m ≠ N := by omega
      have hlt : m < N + 1 := by omega
      rw [if_pos hm, eL2_apply_ne hne, add_zero, if_pos hlt]
    · by_cases heq : m = N
      · subst heq
        rw [if_neg (lt_irrefl _), eL2_apply_self, zero_add, if_pos (Nat.lt_succ_self m)]
      · have hnot : ¬ m < N + 1 := by omega
        rw [if_neg hm, eL2_apply_ne heq, add_zero, if_neg hnot]

private lemma truncL2_mem_Ec {x : L2} (hx : x ∈ Ec) (N : ℕ) : truncL2 x N ∈ Ec := by
  intro m
  rw [truncL2_apply]
  split_ifs
  · exact hx m
  · exact zero_mem_S

private lemma norm_sq_truncL2 (x : L2) (N : ℕ) :
    ‖truncL2 x N‖ ^ 2 = ∑ j ∈ Finset.range N, (x j) ^ 2 := by
  rw [norm_sq_eq_tsum]
  have h : (fun j : ℕ => (truncL2 x N j) ^ 2) = fun j : ℕ => if j < N then (x j) ^ 2 else 0 := by
    ext j
    rw [truncL2_apply]
    split_ifs <;> simp
  rw [h, tsum_eq_sum (s := Finset.range N) (fun j hj => if_neg (by simpa using hj))]
  refine Finset.sum_congr rfl (fun j hj => ?_)
  rw [if_pos (Finset.mem_range.mp hj)]

private lemma tendsto_truncL2 (x : L2) : Tendsto (truncL2 x) atTop (nhds x) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hsum : HasSum (fun j : ℕ => (x j) ^ 2) (‖x‖ ^ 2) := by
    rw [norm_sq_eq_tsum]
    exact (summable_sq x).hasSum
  have htend : Tendsto (fun N => ∑ j ∈ Finset.range N, (x j) ^ 2) atTop (nhds (‖x‖ ^ 2)) :=
    hsum.tendsto_sum_nat
  have hdiff : Tendsto (fun N => ‖x‖ ^ 2 - ∑ j ∈ Finset.range N, (x j) ^ 2) atTop (nhds 0) := by
    have h0 := (tendsto_const_nhds (x := ‖x‖ ^ 2)).sub htend
    rwa [sub_self] at h0
  rw [Metric.tendsto_atTop] at hdiff
  obtain ⟨N₀, hN₀⟩ := hdiff (ε ^ 2) (sq_pos_of_pos hε)
  refine ⟨N₀, fun N hN => ?_⟩
  have hsq : ‖truncL2 x N - x‖ ^ 2 = ‖x‖ ^ 2 - ∑ j ∈ Finset.range N, (x j) ^ 2 := by
    have hadd : (fun j : ℕ => ((truncL2 x N - x) j) ^ 2 + (truncL2 x N j) ^ 2) =
        fun j : ℕ => (x j) ^ 2 := by
      ext j
      change (truncL2 x N j - x j) ^ 2 + (truncL2 x N j) ^ 2 = (x j) ^ 2
      rw [truncL2_apply]
      split_ifs <;> ring
    have htsum : ‖truncL2 x N - x‖ ^ 2 + ‖truncL2 x N‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [norm_sq_eq_tsum, norm_sq_eq_tsum, norm_sq_eq_tsum,
        ← (summable_sq (truncL2 x N - x)).tsum_add (summable_sq (truncL2 x N))]
      congr 1
    rw [norm_sq_truncL2] at htsum
    linarith
  have hlt := hN₀ N hN
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by rw [← hsq]; positivity)] at hlt
  rw [dist_eq_norm]
  rw [← hsq] at hlt
  nlinarith [norm_nonneg (truncL2 x N - x)]

private lemma Ec_no_bounded_clopen {U V : Set L2}
    (hU : IsOpen U) (hV : IsOpen V)
    (hcov : Ec ⊆ U ∪ V) (hdisj : ∀ x ∈ Ec, x ∈ U → x ∉ V)
    (hne : (Ec ∩ U).Nonempty)
    (hbdd : ∃ R : ℝ, ∀ x ∈ Ec ∩ U, ‖x‖ ≤ R) : False := by
  classical
  obtain ⟨R, hR⟩ := hbdd
  obtain ⟨x₀, hx₀Ec, hx₀U⟩ := hne
  have hN_ex : ∃ N : ℕ, truncL2 x₀ N ∈ U := by
    have ht := (tendsto_truncL2 x₀).eventually (hU.mem_nhds hx₀U)
    exact ht.exists
  obtain ⟨N, hNU⟩ := hN_ex
  let P : ℕ → L2 → Prop := fun m v => v ∈ Ec ∧ v ∈ U ∧ ∀ j, N + m ≤ j → v j = 0
  have hstep : ∀ (m : ℕ) (v : L2), P m v →
      ∃ k : ℕ, v + eL2 (N + m) ((1 : ℝ) / ((k : ℝ) + 1)) ∈ U := by
    intro m v hv
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU v hv.2.1
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    refine ⟨k, hball ?_⟩
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_eL2,
      abs_of_pos (by positivity)]
    exact hk
  let nextState : (m : ℕ) → { v : L2 // P m v } → { v : L2 // P (m + 1) v } := fun m s =>
    let k := Nat.find (hstep m s.1 s.2)
    let v' := s.1 + eL2 (N + m) ((1 : ℝ) / ((k : ℝ) + 1))
    ⟨v', by
      refine ⟨?_, Nat.find_spec (hstep m s.1 s.2), ?_⟩
      · intro j
        change s.1 j + eL2 (N + m) ((1 : ℝ) / ((k : ℝ) + 1)) j ∈ S
        by_cases hj : j = N + m
        · subst hj
          rw [s.2.2.2 (N + m) le_rfl, zero_add, eL2_apply_self]
          exact inv_succ_mem_S k
        · rw [eL2_apply_ne hj, add_zero]
          exact s.2.1 j
      · intro j hj
        change s.1 j + eL2 (N + m) ((1 : ℝ) / ((k : ℝ) + 1)) j = 0
        have hne' : j ≠ N + m := by omega
        rw [eL2_apply_ne hne', add_zero]
        exact s.2.2.2 j (by omega)⟩
  let seq : (m : ℕ) → { v : L2 // P m v } := fun m =>
    Nat.rec ⟨truncL2 x₀ N, truncL2_mem_Ec hx₀Ec N, hNU, fun j hj => by
        rw [truncL2_apply, if_neg (by omega)]⟩
      (fun m s => nextState m s) m
  let y : ℕ → L2 := fun m => (seq m).1
  let kseq : ℕ → ℕ := fun m => Nat.find (hstep m (y m) (seq m).2)
  let a : ℕ → ℝ := fun j => if j < N then x₀ j else (1 : ℝ) / ((kseq (j - N) : ℝ) + 1)
  have hy_coord : ∀ m j, y m j = if j < N + m then a j else 0 := by
    intro m
    induction m with
    | zero =>
      intro j
      change truncL2 x₀ N j = if j < N + 0 then a j else 0
      rw [Nat.add_zero, truncL2_apply]
      by_cases hj : j < N
      · rw [if_pos hj, if_pos hj]
        simp [a, hj]
      · rw [if_neg hj, if_neg hj]
    | succ m ih =>
      intro j
      change y m j + eL2 (N + m) ((1 : ℝ) / ((kseq m : ℝ) + 1)) j =
        if j < N + (m + 1) then a j else 0
      rw [ih j]
      by_cases hj1 : j < N + m
      · have hne' : j ≠ N + m := by omega
        have hj2 : j < N + (m + 1) := by omega
        rw [if_pos hj1, eL2_apply_ne hne', add_zero, if_pos hj2]
      · by_cases hj2 : j = N + m
        · subst hj2
          have hlt' : N + m < N + (m + 1) := by omega
          rw [if_neg (lt_irrefl _), eL2_apply_self, zero_add, if_pos hlt']
          have hnot : ¬ (N + m < N) := by omega
          simp [a, hnot]
        · have hnot' : ¬ (j < N + (m + 1)) := by omega
          rw [if_neg hj1, eL2_apply_ne hj2, add_zero, if_neg hnot']
  have hy_norm_sq : ∀ m, ‖y m‖ ^ 2 = ∑ j ∈ Finset.range (N + m), (a j) ^ 2 := by
    intro m
    rw [norm_sq_eq_tsum]
    have hfun : (fun j => (y m j) ^ 2) = fun j => if j < N + m then (a j) ^ 2 else 0 := by
      ext j
      rw [hy_coord m j]
      split_ifs <;> simp
    rw [hfun, tsum_eq_sum (s := Finset.range (N + m)) (fun j hj => if_neg (by simpa using hj))]
    refine Finset.sum_congr rfl (fun j hj => ?_)
    rw [if_pos (Finset.mem_range.mp hj)]
  have ha_sum : Summable (fun j => (a j) ^ 2) := by
    refine summable_of_sum_range_le (c := R ^ 2) (fun j => sq_nonneg _) (fun n => ?_)
    have hle1 : ∑ j ∈ Finset.range n, (a j) ^ 2 ≤ ∑ j ∈ Finset.range (N + n), (a j) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_add_left n N))
        (fun _ _ _ => sq_nonneg _)
    have hle2 : ‖y n‖ ≤ R := hR (y n) ⟨(seq n).2.1, (seq n).2.2.1⟩
    have hle3 : ‖y n‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hle2 2
    linarith [hy_norm_sq n]
  let ylim : L2 := mkL2 a ha_sum
  have hylim_Ec : ylim ∈ Ec := by
    intro j
    change a j ∈ S
    dsimp [a]
    split_ifs
    · exact hx₀Ec j
    · exact inv_succ_mem_S (kseq (j - N))
  have hy_eq_trunc : ∀ m, y m = truncL2 ylim (N + m) := by
    intro m
    ext j
    rw [hy_coord m j, truncL2_apply]
    rfl
  have haddN : Tendsto (fun m : ℕ => N + m) atTop atTop :=
    tendsto_atTop_atTop.mpr (fun b => ⟨b, fun m hm => by omega⟩)
  have hy_tend : Tendsto y atTop (nhds ylim) := by
    have h2 : Tendsto (fun m => truncL2 ylim (N + m)) atTop (nhds ylim) :=
      (tendsto_truncL2 ylim).comp haddN
    simpa only [← hy_eq_trunc] using h2
  have hylim_U : ylim ∈ U := by
    rcases hcov hylim_Ec with h | h
    · exact h
    · exfalso
      obtain ⟨m, hm⟩ := (hy_tend.eventually (hV.mem_nhds h)).exists
      exact hdisj (y m) (seq m).2.1 (seq m).2.2.1 hm
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU ylim hylim_U
  have ha_tend : Tendsto (fun m => (a (N + m)) ^ 2) atTop (nhds 0) :=
    ha_sum.tendsto_atTop_zero.comp haddN
  set δ : ℝ := min (1 / 2) (ε / 4)
  have hδ : 0 < δ := lt_min (by norm_num) (by linarith)
  have hev1 : ∀ᶠ m in atTop, (a (N + m)) ^ 2 < δ ^ 2 :=
    ha_tend.eventually (Iio_mem_nhds (sq_pos_of_pos hδ))
  have hev2 : ∀ᶠ m in atTop, dist (y m) ylim < ε / 2 :=
    hy_tend.eventually (Metric.ball_mem_nhds ylim (by linarith))
  obtain ⟨m, hm1, hm2⟩ := (hev1.and hev2).exists
  have ha_eq : a (N + m) = (1 : ℝ) / ((kseq m : ℝ) + 1) := by
    have hnot : ¬ (N + m < N) := by omega
    simp [a, hnot]
  have ha_lt : a (N + m) < δ := by
    have ha_pos : 0 ≤ a (N + m) := by rw [ha_eq]; positivity
    nlinarith
  have hk_lt_half : (1 : ℝ) / ((kseq m : ℝ) + 1) < 1 / 2 := by
    rw [← ha_eq]
    exact lt_of_lt_of_le ha_lt (min_le_left _ _)
  have hk_pos : 1 ≤ kseq m := by
    have h2 : (2 : ℝ) < (kseq m : ℝ) + 1 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)] at hk_lt_half
      linarith
    have hnat : 2 < kseq m + 1 := by exact_mod_cast h2
    omega
  let k' : ℕ := kseq m - 1
  have hk'_lt : k' < kseq m := by omega
  have hk'_cast : ((k' : ℝ) + 1) = (kseq m : ℝ) := by
    have : k' + 1 = kseq m := by omega
    exact_mod_cast this
  let z : L2 := y m + eL2 (N + m) ((1 : ℝ) / ((k' : ℝ) + 1))
  have hz_not_U : z ∉ U := Nat.find_min (hstep m (y m) (seq m).2) hk'_lt
  have hz_in_U : z ∈ U := by
    refine hball ?_
    rw [Metric.mem_ball, dist_eq_norm]
    have hsub : z - ylim = (y m - ylim) + eL2 (N + m) ((1 : ℝ) / ((k' : ℝ) + 1)) := by
      dsimp [z]; abel
    rw [hsub, hk'_cast]
    have htri := norm_add_le (y m - ylim) (eL2 (N + m) ((1 : ℝ) / (kseq m : ℝ)))
    have hkm_pos : (0 : ℝ) < (kseq m : ℝ) := by exact_mod_cast (by omega : 0 < kseq m)
    rw [norm_eL2, abs_of_pos (by positivity)] at htri
    have hinv_le : (1 : ℝ) / (kseq m : ℝ) ≤ 2 * a (N + m) := by
      rw [ha_eq]
      have hkm1 : (1 : ℝ) ≤ (kseq m : ℝ) := by exact_mod_cast hk_pos
      rw [mul_one_div, div_le_div_iff₀ hkm_pos (by positivity)]
      linarith
    have h2a : 2 * a (N + m) < ε / 2 := by
      have : a (N + m) < ε / 4 := lt_of_lt_of_le ha_lt (min_le_right _ _)
      linarith
    rw [dist_eq_norm] at hm2
    linarith
  exact hz_not_U hz_in_U

private def rightShiftFun (x : L2) : ℕ → ℝ
  | 0 => 0
  | n + 1 => x n

private lemma summable_sq_rightShift (x : L2) :
    Summable (fun n => (rightShiftFun x n) ^ 2) := by
  rw [← summable_nat_add_iff 1]
  exact summable_sq x

private noncomputable def rightShift (x : L2) : L2 :=
  mkL2 (rightShiftFun x) (summable_sq_rightShift x)

private lemma rightShift_sub (x y : L2) : rightShift (x - y) = rightShift x - rightShift y := by
  ext n
  change rightShiftFun (x - y) n = rightShiftFun x n - rightShiftFun y n
  cases n with
  | zero => simp [rightShiftFun]
  | succ n => rfl

private lemma norm_rightShift (x : L2) : ‖rightShift x‖ = ‖x‖ := by
  have hsq : ‖rightShift x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [norm_sq_eq_tsum, norm_sq_eq_tsum, tsum_zero_add (summable_sq (rightShift x))]
    change (rightShiftFun x 0) ^ 2 + ∑' n, (rightShiftFun x (n + 1)) ^ 2 = ∑' n, (x n) ^ 2
    simp [rightShiftFun]
  nlinarith [norm_nonneg (rightShift x), norm_nonneg x]

private lemma isometry_rightShift : Isometry rightShift := by
  rw [isometry_iff_dist_eq]
  intro x y
  rw [dist_eq_norm, dist_eq_norm, ← rightShift_sub, norm_rightShift]

private noncomputable def shift1 (x : L2) : L2 :=
  eL2 0 1 + rightShift x

private lemma shift1_zero (x : L2) : shift1 x 0 = 1 := by
  change eL2 0 1 0 + rightShiftFun x 0 = 1
  rw [eL2_apply_self]
  simp [rightShiftFun]

private lemma shift1_succ (x : L2) (n : ℕ) : shift1 x (n + 1) = x n := by
  change eL2 0 1 (n + 1) + rightShiftFun x (n + 1) = x n
  rw [eL2_apply_ne (Nat.succ_ne_zero n)]
  simp [rightShiftFun]

private lemma norm_sq_shift1 (x : L2) : ‖shift1 x‖ ^ 2 = 1 + ‖x‖ ^ 2 := by
  rw [norm_sq_eq_tsum, norm_sq_eq_tsum, tsum_zero_add (summable_sq (shift1 x))]
  rw [shift1_zero]
  simp only [one_pow, shift1_succ]

private lemma continuous_shift1 : Continuous shift1 :=
  continuous_const.add isometry_rightShift.continuous

private noncomputable def invMap (x : L2) : L2 :=
  ((1 : ℝ) / (1 + ‖x‖ ^ 2)) • shift1 x

private lemma invMap_zero (x : L2) : invMap x 0 = 1 / (1 + ‖x‖ ^ 2) := by
  change ((1 : ℝ) / (1 + ‖x‖ ^ 2)) * shift1 x 0 = 1 / (1 + ‖x‖ ^ 2)
  rw [shift1_zero, mul_one]

private lemma invMap_succ (x : L2) (n : ℕ) : invMap x (n + 1) = x n / (1 + ‖x‖ ^ 2) := by
  change ((1 : ℝ) / (1 + ‖x‖ ^ 2)) * shift1 x (n + 1) = x n / (1 + ‖x‖ ^ 2)
  rw [shift1_succ, one_div, div_eq_inv_mul]

private lemma norm_sq_invMap (x : L2) : ‖invMap x‖ ^ 2 = 1 / (1 + ‖x‖ ^ 2) := by
  dsimp [invMap]
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), mul_pow, norm_sq_shift1]
  have hpos : (0 : ℝ) < 1 + ‖x‖ ^ 2 := by positivity
  field_simp

private lemma invMap_zero_eq_norm_sq (x : L2) : invMap x 0 = ‖invMap x‖ ^ 2 := by
  rw [invMap_zero, norm_sq_invMap]

private lemma continuous_invMap : Continuous invMap := by
  have hscalar : Continuous (fun x : L2 => (1 : ℝ) / (1 + ‖x‖ ^ 2)) :=
    continuous_const.div (continuous_const.add (continuous_norm.pow 2))
      (fun x : L2 => by positivity)
  exact hscalar.smul continuous_shift1

private lemma summable_sq_leftShift (p : L2) : Summable (fun n => (p (n + 1)) ^ 2) :=
  (summable_nat_add_iff 1).mpr (summable_sq p)

private noncomputable def leftShift (p : L2) : L2 :=
  mkL2 (fun n => p (n + 1)) (summable_sq_leftShift p)

private lemma leftShift_sub (p q : L2) : leftShift (p - q) = leftShift p - leftShift q := by
  ext n
  rfl

private lemma norm_leftShift_le (p : L2) : ‖leftShift p‖ ≤ ‖p‖ := by
  have hsq : ‖leftShift p‖ ^ 2 ≤ ‖p‖ ^ 2 := by
    rw [norm_sq_eq_tsum, norm_sq_eq_tsum, tsum_zero_add (summable_sq p)]
    change ∑' n, (p (n + 1)) ^ 2 ≤ (p 0) ^ 2 + ∑' n, (p (n + 1)) ^ 2
    linarith [sq_nonneg (p 0)]
  nlinarith [norm_nonneg (leftShift p), norm_nonneg p]

private lemma continuous_leftShift : Continuous leftShift := by
  refine continuous_iff_continuousAt.mpr (fun p => ?_)
  rw [Metric.continuousAt_iff]
  intro ε hε
  refine ⟨ε, hε, fun q hq => ?_⟩
  rw [dist_eq_norm] at hq ⊢
  rw [← leftShift_sub]
  exact lt_of_le_of_lt (norm_leftShift_le (q - p)) hq

private noncomputable def backMap (p : L2) : L2 :=
  (p 0)⁻¹ • leftShift p

private lemma backMap_invMap (x : L2) : backMap (invMap x) = x := by
  ext n
  change ((invMap x 0)⁻¹) * (invMap x (n + 1)) = x n
  rw [invMap_zero, invMap_succ]
  have hpos : (0 : ℝ) < 1 + ‖x‖ ^ 2 := by positivity
  field_simp

private lemma continuousAt_backMap {p : L2} (hp : p 0 ≠ 0) : ContinuousAt backMap p :=
  ((continuous_eval_L2 0).continuousAt.inv₀ hp).smul continuous_leftShift.continuousAt

private def C_L2 : Set L2 := insert 0 (invMap '' Ec)

private lemma C_L2_coord0 {p : L2} (hp : p ∈ C_L2) : p 0 = ‖p‖ ^ 2 := by
  rcases hp with rfl | ⟨x, _, rfl⟩
  · simp
  · exact invMap_zero_eq_norm_sq x

private lemma C_L2_nontrivial : C_L2.Nontrivial := by
  refine ⟨0, Set.mem_insert _ _, invMap 0, Set.mem_insert_of_mem _ ⟨0, zero_mem_Ec, rfl⟩, ?_⟩
  intro h
  have h0 : (0 : L2) 0 = invMap 0 0 := congrArg (fun q : L2 => q 0) h
  rw [invMap_zero] at h0
  simp at h0

private lemma isClosed_C_L2 : IsClosed C_L2 := by
  rw [← isSeqClosed_iff_isClosed]
  intro u p hu htend
  by_cases hp0 : p = 0
  · subst hp0
    exact Set.mem_insert _ _
  · have hp_coord : p 0 = ‖p‖ ^ 2 := by
      have h1 : Tendsto (fun n => u n 0) atTop (nhds (p 0)) :=
        (continuous_eval_L2 0).continuousAt.tendsto.comp htend
      have h2 : Tendsto (fun n => ‖u n‖ ^ 2) atTop (nhds (‖p‖ ^ 2)) :=
        (continuous_norm.pow 2).continuousAt.tendsto.comp htend
      have heq : (fun n => u n 0) = fun n => ‖u n‖ ^ 2 := funext (fun n => C_L2_coord0 (hu n))
      rw [heq] at h1
      exact tendsto_nhds_unique h1 h2
    have hp0_ne : p 0 ≠ 0 := by
      rw [hp_coord]
      exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hp0)
    have hev_ne : ∀ᶠ n in atTop, u n ≠ 0 :=
      htend.eventually (isOpen_ne.mem_nhds hp0)
    have hev_Ec : ∀ᶠ n in atTop, backMap (u n) ∈ Ec := by
      refine hev_ne.mono (fun n hn => ?_)
      rcases hu n with h0 | ⟨x, hx, hux⟩
      · exact absurd h0 hn
      · rw [← hux, backMap_invMap]
        exact hx
    have hev_eq : ∀ᶠ n in atTop, invMap (backMap (u n)) = u n := by
      refine hev_ne.mono (fun n hn => ?_)
      rcases hu n with h0 | ⟨x, _, hux⟩
      · exact absurd h0 hn
      · rw [← hux, backMap_invMap]
    have hback_tend : Tendsto (fun n => backMap (u n)) atTop (nhds (backMap p)) :=
      (continuousAt_backMap hp0_ne).tendsto.comp htend
    have hback_Ec : backMap p ∈ Ec :=
      isClosed_Ec.mem_of_tendsto hback_tend hev_Ec
    have hinv_tend : Tendsto (fun n => invMap (backMap (u n))) atTop (nhds (invMap (backMap p))) :=
      continuous_invMap.continuousAt.tendsto.comp hback_tend
    have hinv_tend' : Tendsto (fun n => invMap (backMap (u n))) atTop (nhds p) :=
      htend.congr' (hev_eq.mono (fun _ h => h.symm))
    have hpeq : invMap (backMap p) = p := tendsto_nhds_unique hinv_tend hinv_tend'
    exact Set.mem_insert_of_mem _ ⟨backMap p, hback_Ec, hpeq⟩

private lemma isConnected_C_L2 : IsConnected C_L2 := by
  refine ⟨⟨0, Set.mem_insert _ _⟩, ?_⟩
  intro U V hU hV hcov hCU hCV
  by_contra hdisj
  have hdisj' : ∀ p ∈ C_L2, p ∈ U → p ∉ V := by
    intro p hp hpU hpV
    exact hdisj ⟨p, hp, hpU, hpV⟩
  have haux : ∀ (A B : Set L2), IsOpen A → IsOpen B → C_L2 ⊆ A ∪ B →
      (∀ p ∈ C_L2, p ∈ A → p ∉ B) → (C_L2 ∩ A).Nonempty → (0 : L2) ∈ B → False := by
    intro A B hA hB hcovAB hdisjAB hCA h0B
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hB 0 h0B
    refine Ec_no_bounded_clopen (hA.preimage continuous_invMap) (hB.preimage continuous_invMap)
      ?_ ?_ ?_ ?_
    · intro x hx
      exact hcovAB (Set.mem_insert_of_mem _ ⟨x, hx, rfl⟩)
    · intro x hx hxA hxB
      exact hdisjAB (invMap x) (Set.mem_insert_of_mem _ ⟨x, hx, rfl⟩) hxA hxB
    · obtain ⟨p, hpC, hpA⟩ := hCA
      rcases hpC with rfl | ⟨x, hx, rfl⟩
      · exact absurd h0B (hdisjAB 0 (Set.mem_insert _ _) hpA)
      · exact ⟨x, hx, hpA⟩
    · refine ⟨1 / δ, fun x ⟨hxEc, hxA⟩ => ?_⟩
      have hnotB : invMap x ∉ B :=
        hdisjAB (invMap x) (Set.mem_insert_of_mem _ ⟨x, hxEc, rfl⟩) hxA
      have hge : δ ≤ ‖invMap x‖ := by
        by_contra hnot
        have hlt : ‖invMap x‖ < δ := lt_of_not_ge hnot
        exact hnotB (hball (by simpa [Metric.mem_ball, dist_eq_norm] using hlt))
      have hsq : δ ^ 2 ≤ 1 / (1 + ‖x‖ ^ 2) := by
        rw [← norm_sq_invMap]
        exact pow_le_pow_left₀ hδ.le hge 2
      have hmul : δ ^ 2 * (1 + ‖x‖ ^ 2) ≤ 1 := by
        have hpos : (0 : ℝ) < 1 + ‖x‖ ^ 2 := by positivity
        rwa [le_div_iff₀ hpos] at hsq
      have hle_sq : ‖x‖ ^ 2 ≤ (1 / δ) ^ 2 := by
        have hδ2 : 0 < δ ^ 2 := sq_pos_of_pos hδ
        rw [one_div, inv_pow]
        nlinarith [mul_inv_cancel₀ hδ2.ne']
      nlinarith [norm_nonneg x, (by positivity : (0 : ℝ) ≤ 1 / δ)]
  rcases hcov (Set.mem_insert _ _) with h0U | h0V
  · exact haux V U hV hU (by rwa [Set.union_comm])
      (fun p hp hpV hpU => hdisj' p hp hpU hpV) hCV h0U
  · exact haux U V hU hV hcov hdisj' hCU h0V

private def F_L2 : ℕ → Set L2
  | 0 => {0}
  | n + 1 => C_L2 ∩ { p : L2 | (1 : ℝ) / ((n : ℝ) + 1) ≤ ‖p‖ }

private lemma isClosed_F_L2 (n : ℕ) : IsClosed (F_L2 n) := by
  cases n with
  | zero => exact isClosed_singleton
  | succ n => exact isClosed_C_L2.inter (isClosed_le continuous_const continuous_norm)

private lemma isTotallyDisconnected_F_L2 (n : ℕ) : IsTotallyDisconnected (F_L2 n) := by
  cases n with
  | zero =>
    intro t ht _
    exact Set.subsingleton_singleton.anti ht
  | succ n =>
    intro t ht htconn p hp q hq
    have hcoord_pos : ∀ r ∈ t, r 0 ≠ 0 := by
      intro r hr
      have ⟨hrC, hrnorm⟩ := ht hr
      rw [C_L2_coord0 hrC]
      have hpos : (0 : ℝ) < ‖r‖ := lt_of_lt_of_le (by positivity) hrnorm
      exact pow_ne_zero 2 hpos.ne'
    have hcont : ContinuousOn backMap t :=
      fun r hr => (continuousAt_backMap (hcoord_pos r hr)).continuousWithinAt
    have himg : IsPreconnected (backMap '' t) := htconn.image backMap hcont
    have hsub : backMap '' t ⊆ Ec := by
      rintro _ ⟨r, hr, rfl⟩
      rcases (ht hr).1 with rfl | ⟨x, hx, rfl⟩
      · exfalso
        exact hcoord_pos 0 hr rfl
      · rw [backMap_invMap]
        exact hx
    have hbeq : backMap p = backMap q :=
      isTotallyDisconnected_Ec _ hsub himg ⟨p, hp, rfl⟩ ⟨q, hq, rfl⟩
    have hinv : ∀ r ∈ t, invMap (backMap r) = r := by
      intro r hr
      rcases (ht hr).1 with rfl | ⟨x, _, rfl⟩
      · exfalso
        exact hcoord_pos 0 hr rfl
      · rw [backMap_invMap]
    rw [← hinv p hp, ← hinv q hq, hbeq]

private lemma C_L2_eq_iUnion_F_L2 : C_L2 = ⋃ n : ℕ, F_L2 n := by
  ext p
  constructor
  · intro hp
    by_cases hp0 : p = 0
    · subst hp0
      exact Set.mem_iUnion.mpr ⟨0, rfl⟩
    · have hpos : 0 < ‖p‖ := norm_pos_iff.mpr hp0
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
      exact Set.mem_iUnion.mpr ⟨n + 1, hp, hn.le⟩
  · intro hp
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hp
    cases n with
    | zero =>
      rw [Set.mem_singleton_iff.mp hn]
      exact Set.mem_insert _ _
    | succ n => exact hn.1

private lemma exists_isometry_L2 (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (hinf : ¬ FiniteDimensional ℝ H) :
    ∃ φ : L2 → H, Isometry φ := by
  classical
  obtain ⟨w, b, -⟩ := exists_hilbertBasis ℝ H
  have : Infinite w := by
    by_contra hnot
    have : Finite w := not_infinite_iff_finite.mp hnot
    let T : H →ₗ[ℝ] (w → ℝ) :=
      { toFun := fun v i => b.repr v i
        map_add' := fun v u => by ext i; simp
        map_smul' := fun c v => by ext i; simp }
    have hTinj : Function.Injective T := by
      intro v u hvu
      apply b.repr.injective
      ext i
      exact congrFun hvu i
    exact hinf (Module.Finite.of_injective T hTinj)
  let emb : ℕ ↪ w := Infinite.natEmbedding w
  have hmem : ∀ x : L2, Memℓp (Function.extend emb (fun n : ℕ => x n) 0) 2 := by
    intro x
    let f : ℕ → ℝ := fun n => x n
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal), two_toReal]
    have hzero : ∀ i : w, i ∉ Set.range emb →
        ‖Function.extend emb f 0 i‖ ^ (2 : ℝ) = 0 := by
      intro i hi
      rw [Function.extend_apply' _ _ _ hi]
      simp
    rw [← Function.Injective.summable_iff emb.injective hzero]
    refine (summable_sq x).congr (fun n => ?_)
    change (x n) ^ 2 = ‖Function.extend emb f 0 (emb n)‖ ^ (2 : ℝ)
    rw [emb.injective.extend_apply, Real.rpow_two, Real.norm_eq_abs, sq_abs]
  let ψ : L2 → lp (fun _ : w => ℝ) 2 := fun x =>
    ⟨Function.extend emb (fun n : ℕ => x n) 0, hmem x⟩
  have hψ_sub : ∀ x y : L2, ψ (x - y) = ψ x - ψ y := by
    intro x y
    ext i
    change Function.extend emb (fun n : ℕ => (x - y) n) 0 i =
      Function.extend emb (fun n : ℕ => x n) 0 i - Function.extend emb (fun n : ℕ => y n) 0 i
    by_cases hi : i ∈ Set.range emb
    · rcases hi with ⟨n, rfl⟩
      rw [emb.injective.extend_apply, emb.injective.extend_apply, emb.injective.extend_apply]
      rfl
    · rw [Function.extend_apply' _ _ _ hi, Function.extend_apply' _ _ _ hi,
        Function.extend_apply' _ _ _ hi]
      simp
  have hψ_norm : ∀ x : L2, ‖ψ x‖ = ‖x‖ := by
    intro x
    have hsq : ‖ψ x‖ ^ 2 = ‖x‖ ^ 2 := by
      have h1 := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal) (ψ x)
      rw [two_toReal, Real.rpow_two] at h1
      rw [h1, norm_sq_eq_tsum]
      have hzero : ∀ i : w, i ∉ Set.range emb →
          ‖(ψ x) i‖ ^ (2 : ℝ) = 0 := by
        intro i hi
        change ‖Function.extend emb (fun n : ℕ => x n) 0 i‖ ^ (2 : ℝ) = 0
        rw [Function.extend_apply' _ _ _ hi]
        simp
      have hsupp : Function.support (fun i : w => ‖(ψ x) i‖ ^ (2 : ℝ)) ⊆ Set.range emb :=
        Function.support_subset_iff'.mpr hzero
      rw [← emb.injective.tsum_eq hsupp]
      congr 1
      ext n
      change ‖Function.extend emb (fun m : ℕ => x m) 0 (emb n)‖ ^ (2 : ℝ) = (x n) ^ 2
      rw [emb.injective.extend_apply, Real.rpow_two, Real.norm_eq_abs, sq_abs]
    nlinarith [norm_nonneg (ψ x), norm_nonneg x]
  have hψ_iso : Isometry ψ := by
    rw [isometry_iff_dist_eq]
    intro x y
    rw [dist_eq_norm, dist_eq_norm, ← hψ_sub, hψ_norm]
  exact ⟨fun x => b.repr.symm (ψ x), b.repr.symm.isometry.comp hψ_iso⟩

private lemma isClosed_image_of_isometry {H : Type} [MetricSpace H]
    {φ : L2 → H} (hφ : Isometry φ) {A : Set L2} (hA : IsClosed A) :
    IsClosed (φ '' A) := by
  rw [← isSeqClosed_iff_isClosed]
  intro u y hu htend
  choose v hvA hvu using hu
  have hcauchy_u : CauchySeq u := htend.cauchySeq
  have hcauchy_v : CauchySeq v := by
    rw [Metric.cauchySeq_iff] at hcauchy_u ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hcauchy_u ε hε
    refine ⟨N, fun m hm n hn => ?_⟩
    rw [← hφ.dist_eq, hvu m, hvu n]
    exact hN m hm n hn
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hcauchy_v
  have hxA : x ∈ A := hA.mem_of_tendsto hx (Eventually.of_forall hvA)
  have hφtend : Tendsto u atTop (nhds (φ x)) := by
    have h1 := hφ.continuous.continuousAt.tendsto.comp hx
    exact h1.congr (fun n => hvu n)
  exact ⟨x, hxA, tendsto_nhds_unique hφtend htend⟩

private lemma exists_open_preimage_of_isometry {H : Type} [MetricSpace H]
    {φ : L2 → H} (hφ : Isometry φ) {U : Set L2} (hU : IsOpen U) :
    ∃ U' : Set H, IsOpen U' ∧ φ ⁻¹' U' = U := by
  refine ⟨⋃ x ∈ U, ⋃ r : ℝ, ⋃ (_ : Metric.ball x r ⊆ U), Metric.ball (φ x) r, ?_, ?_⟩
  · exact isOpen_biUnion (fun _ _ => isOpen_iUnion (fun _ => isOpen_iUnion (fun _ => Metric.isOpen_ball)))
  · ext x
    simp only [Set.mem_preimage, Set.mem_iUnion, Metric.mem_ball]
    constructor
    · rintro ⟨y, _, r, hball, hdist⟩
      rw [hφ.dist_eq] at hdist
      exact hball hdist
    · intro hx
      obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU x hx
      exact ⟨x, hx, r, hball, by simpa using hr⟩

private lemma isTotallyDisconnected_image_of_isometry {H : Type} [MetricSpace H]
    {φ : L2 → H} (hφ : Isometry φ) {A : Set L2} (hA : IsTotallyDisconnected A) :
    IsTotallyDisconnected (φ '' A) := by
  intro t ht htconn
  have hpre_sub : φ ⁻¹' t ⊆ A := by
    intro x hx
    rcases ht hx with ⟨x', hx', hxx'⟩
    rwa [← hφ.injective hxx']
  have hpre_conn : IsPreconnected (φ ⁻¹' t) := by
    intro U V hU hV hcov hneU hneV
    obtain ⟨U', hU', rfl⟩ := exists_open_preimage_of_isometry hφ hU
    obtain ⟨V', hV', rfl⟩ := exists_open_preimage_of_isometry hφ hV
    have hcov' : t ⊆ U' ∪ V' := by
      intro y hy
      rcases ht hy with ⟨x, _, rfl⟩
      exact hcov hy
    have hneU' : (t ∩ U').Nonempty := by
      obtain ⟨x, hx1, hx2⟩ := hneU
      exact ⟨φ x, hx1, hx2⟩
    have hneV' : (t ∩ V').Nonempty := by
      obtain ⟨x, hx1, hx2⟩ := hneV
      exact ⟨φ x, hx1, hx2⟩
    obtain ⟨y, hy, hyU', hyV'⟩ := htconn U' V' hU' hV' hcov' hneU' hneV'
    rcases ht hy with ⟨x, _, rfl⟩
    exact ⟨x, hy, hyU', hyV'⟩
  have hsub : (φ ⁻¹' t).Subsingleton := hA _ hpre_sub hpre_conn
  intro y₁ hy₁ y₂ hy₂
  rcases ht hy₁ with ⟨x₁, _, rfl⟩
  rcases ht hy₂ with ⟨x₂, _, rfl⟩
  exact congrArg φ (hsub hy₁ hy₂)

end OMA_mo_35585

theorem OMA.solution : type_of% @OMA.S_mo_35585.main := by
  intro H _ _ _ _ hinf
  obtain ⟨φ, hφ⟩ := OMA_mo_35585.exists_isometry_L2 H hinf
  have hnt : (φ '' OMA_mo_35585.C_L2).Nontrivial := by
    obtain ⟨a, ha, b, hb, hab⟩ := OMA_mo_35585.C_L2_nontrivial
    exact ⟨φ a, ⟨a, ha, rfl⟩, φ b, ⟨b, hb, rfl⟩, hφ.injective.ne hab⟩
  refine ⟨φ '' OMA_mo_35585.C_L2,
    OMA_mo_35585.isClosed_image_of_isometry hφ OMA_mo_35585.isClosed_C_L2,
    OMA_mo_35585.isConnected_C_L2.image φ hφ.continuous.continuousOn,
    hnt,
    fun n => φ '' OMA_mo_35585.F_L2 n,
    fun n => ⟨OMA_mo_35585.isClosed_image_of_isometry hφ (OMA_mo_35585.isClosed_F_L2 n),
      OMA_mo_35585.isTotallyDisconnected_image_of_isometry hφ
        (OMA_mo_35585.isTotallyDisconnected_F_L2 n)⟩,
    ?_⟩
  rw [OMA_mo_35585.C_L2_eq_iUnion_F_L2, Set.image_iUnion]
