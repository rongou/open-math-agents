import OMAStatements.S_mo_397823

namespace OMASol397823

open Real Filter Topology

/-- Gibbs inequality, termwise: `q' (log q - log q') ≤ q - q'`, with equality only at `q' = q`. -/
theorem term_le {q q' : ℝ} (hq : 0 < q) (hq' : 0 ≤ q') :
    q' * (log q - log q') ≤ q - q' ∧ (q' * (log q - log q') = q - q' → q' = q) := by
  rcases hq'.eq_or_lt with h0 | hpos
  · subst h0
    refine ⟨by simp; exact hq.le, fun h => ?_⟩
    simp at h; linarith
  · have hy : 0 < q / q' := div_pos hq hpos
    have hlog : log q - log q' = log (q / q') := (log_div hq.ne' hpos.ne').symm
    have h1 := log_le_sub_one_of_pos hy
    have hmul : q' * (q / q' - 1) = q - q' := by field_simp
    refine ⟨?_, fun h => ?_⟩
    · rw [hlog, ← hmul]; exact mul_le_mul_of_nonneg_left h1 hpos.le
    · rw [hlog, ← hmul] at h
      have h2 : log (q / q') = q / q' - 1 := mul_left_cancel₀ hpos.ne' h
      by_contra hne
      have hl : log (q / q') ≠ 0 := by
        intro hl
        have : q / q' = 1 := by rw [← exp_log hy, hl, exp_zero]
        exact hne ((div_eq_one_iff_eq hpos.ne').1 this).symm
      have := add_one_lt_exp hl
      rw [exp_log hy] at this
      linarith

end OMASol397823

open OMASol397823 Real Filter Topology in
/-- Solve the two moment equations for the Gibbs family `q_n ∝ exp(e_n + b n/N)` by the
intermediate value theorem (the tilted mean tends to `±1` as `b → ±∞`); the Gibbs inequality
`log y ≤ y - 1` then shows it is the unique maximiser. -/
theorem OMA.solution : type_of% @OMA.S_mo_397823.main := by
  intro N hN e x hx1 hx2
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  set v : Fin (2 * N + 1) → ℝ := fun i => (((i : ℕ) : ℝ) - N) / N with hv
  have hvle : ∀ i, v i ≤ 1 := by
    intro i
    simp only [hv]
    rw [div_le_one hNr]
    have : ((i : ℕ) : ℝ) ≤ 2 * N := by exact_mod_cast (by omega : (i : ℕ) ≤ 2 * N)
    linarith
  have hvge : ∀ i, -1 ≤ v i := by
    intro i
    simp only [hv]
    rw [le_div_iff₀ hNr]
    have : (0 : ℝ) ≤ ((i : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith
  let top : Fin (2 * N + 1) := ⟨2 * N, by omega⟩
  let bot : Fin (2 * N + 1) := ⟨0, by omega⟩
  have hvtop : v top = 1 := by
    simp only [hv, top]; push_cast; field_simp; ring
  have hvbot : v bot = -1 := by
    simp only [hv, bot]; push_cast; field_simp; ring
  -- the moment function
  let g : ℝ → ℝ := fun b => ∑ i, (v i - x) * exp (e i + b * v i)
  have hgc : Continuous g := by fun_prop
  -- positive value for large b
  obtain ⟨bp, hbp⟩ : ∃ b, 0 < g b := by
    let h : ℝ → ℝ := fun b => ∑ i, (v i - x) * exp (e i) * exp (b * (v i - 1))
    have hgh : ∀ b, g b = exp b * h b := by
      intro b
      simp only [g, h, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have : exp (e i + b * v i) = exp b * exp (e i) * exp (b * (v i - 1)) := by
        rw [← exp_add, ← exp_add]; congr 1; ring
      rw [this]; ring
    let L : Fin (2 * N + 1) → ℝ := fun i => if v i = 1 then 1 else 0
    have hL : ∀ i, Tendsto (fun b : ℝ => exp (b * (v i - 1))) atTop (𝓝 (L i)) := by
      intro i
      by_cases hi : v i = 1
      · simp only [L, hi, if_true, sub_self, mul_zero, exp_zero]; exact tendsto_const_nhds
      · simp only [L, hi, if_false]
        have hneg : v i - 1 < 0 := by have := hvle i; exact sub_neg.2 (lt_of_le_of_ne this hi)
        exact tendsto_exp_atBot.comp (tendsto_id.atTop_mul_const_of_neg hneg)
    have hlim : Tendsto h atTop (𝓝 (∑ i, (v i - x) * exp (e i) * L i)) :=
      tendsto_finsetSum _ fun i _ => (hL i).const_mul _
    have hpos : 0 < ∑ i, (v i - x) * exp (e i) * L i := by
      apply Finset.sum_pos'
      · intro i _
        by_cases hi : v i = 1
        · simp only [L, hi, if_true, mul_one]
          exact mul_nonneg (by linarith) (exp_pos _).le
        · simp [L, hi]
      · refine ⟨top, Finset.mem_univ _, ?_⟩
        simp only [L, hvtop, if_true, mul_one]
        exact mul_pos (by linarith) (exp_pos _)
    obtain ⟨b, hb⟩ := (hlim.eventually (lt_mem_nhds hpos)).exists
    exact ⟨b, by rw [hgh]; exact mul_pos (exp_pos _) hb⟩
  -- negative value for very negative b
  obtain ⟨bn, hbn⟩ : ∃ b, g b < 0 := by
    let h : ℝ → ℝ := fun b => ∑ i, (x - v i) * exp (e i) * exp (b * (v i + 1))
    have hgh : ∀ b, g b = -(exp (-b) * h b) := by
      intro b
      simp only [g, h, Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have : exp (e i + b * v i) = exp (-b) * exp (e i) * exp (b * (v i + 1)) := by
        rw [← exp_add, ← exp_add]; congr 1; ring
      rw [this]; ring
    let L : Fin (2 * N + 1) → ℝ := fun i => if v i = -1 then 1 else 0
    have hL : ∀ i, Tendsto (fun b : ℝ => exp (b * (v i + 1))) atBot (𝓝 (L i)) := by
      intro i
      by_cases hi : v i = -1
      · simp only [L, hi, if_true, neg_add_cancel, mul_zero, exp_zero]; exact tendsto_const_nhds
      · simp only [L, hi, if_false]
        have hp : 0 < v i + 1 := by
          have := hvge i
          have : -1 < v i := lt_of_le_of_ne this (Ne.symm hi)
          linarith
        exact tendsto_exp_atBot.comp (tendsto_id.atBot_mul_const hp)
    have hlim : Tendsto h atBot (𝓝 (∑ i, (x - v i) * exp (e i) * L i)) :=
      tendsto_finsetSum _ fun i _ => (hL i).const_mul _
    have hpos : 0 < ∑ i, (x - v i) * exp (e i) * L i := by
      apply Finset.sum_pos'
      · intro i _
        by_cases hi : v i = -1
        · simp only [L, hi, if_true, mul_one]
          exact mul_nonneg (by linarith) (exp_pos _).le
        · simp [L, hi]
      · refine ⟨bot, Finset.mem_univ _, ?_⟩
        simp only [L, hvbot, if_true, mul_one]
        exact mul_pos (by linarith) (exp_pos _)
    obtain ⟨b, hb⟩ := (hlim.eventually (lt_mem_nhds hpos)).exists
    exact ⟨b, by rw [hgh]; have := mul_pos (exp_pos (-b)) hb; linarith⟩
  obtain ⟨b, hb⟩ : ∃ b, g b = 0 := by
    have := intermediate_value_univ bn bp hgc ⟨hbn.le, hbp.le⟩
    obtain ⟨b, hb⟩ := this
    exact ⟨b, hb⟩
  -- the Gibbs distribution
  set W : ℝ := ∑ i, exp (e i + b * v i) with hW
  have hWpos : 0 < W := Finset.sum_pos (fun i _ => exp_pos _) Finset.univ_nonempty
  set a : ℝ := -log W with ha
  set q : Fin (2 * N + 1) → ℝ := fun i => exp (e i + a + b * v i) with hq
  have hqW : ∀ i, q i = exp (e i + b * v i) / W := by
    intro i
    simp only [hq, ha]
    rw [show e i + -log W + b * v i = (e i + b * v i) + -log W by ring, exp_add, exp_neg,
      exp_log hWpos, div_eq_mul_inv]
  have hqpos : ∀ i, 0 < q i := fun i => exp_pos _
  have hsum : ∑ i, q i = 1 := by
    simp only [hqW, ← Finset.sum_div, ← hW]; exact div_self hWpos.ne'
  have hmean : ∑ i, v i * q i = x := by
    simp only [hqW, mul_div_assoc', ← Finset.sum_div]
    rw [div_eq_iff hWpos.ne']
    have : ∑ i, v i * exp (e i + b * v i) = g b + x * W := by
      simp only [g, hW, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_; ring
    rw [this, hb, zero_add]
  have hlogq : ∀ i, log (q i) = e i + a + b * v i := fun i => log_exp _
  have hobjq : OMA.S_mo_397823.obj e q = -a - b * x := by
    simp only [OMA.S_mo_397823.obj, hlogq]
    have : ∀ i, (e i - (e i + a + b * v i)) * q i = -a * q i - b * (v i * q i) := fun i => by ring
    simp only [this, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum, hmean]
    ring
  refine ⟨q, ⟨fun i => (hqpos i).le, hsum, hmean⟩, fun q' hq' => ?_, a, b, fun i => rfl⟩
  obtain ⟨hq'0, hq'1, hq'2⟩ := hq'
  change ∑ i, v i * q' i = x at hq'2
  have hobj' : OMA.S_mo_397823.obj e q' =
      ∑ i, q' i * (log (q i) - log (q' i)) + (-a - b * x) := by
    simp only [OMA.S_mo_397823.obj, hlogq]
    have : ∀ i, (e i - log (q' i)) * q' i =
        q' i * (e i + a + b * v i - log (q' i)) + (-a * q' i - b * (v i * q' i)) := fun i => by ring
    simp only [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hq'1, hq'2]
    ring
  have hT := fun i => term_le (hqpos i) (hq'0 i)
  have hsumle : ∑ i, q' i * (log (q i) - log (q' i)) ≤ ∑ i, (q i - q' i) :=
    Finset.sum_le_sum fun i _ => (hT i).1
  have hzero : ∑ i, (q i - q' i) = 0 := by rw [Finset.sum_sub_distrib, hsum, hq'1, sub_self]
  refine ⟨by rw [hobj', hobjq]; linarith, fun heq => ?_⟩
  have hs : ∑ i, q' i * (log (q i) - log (q' i)) = ∑ i, (q i - q' i) := by
    rw [hobj', hobjq] at heq; linarith
  have hall := (Finset.sum_eq_sum_iff_of_le (fun i _ => (hT i).1)).1 hs
  funext i
  exact (hT i).2 (hall i (Finset.mem_univ _))
