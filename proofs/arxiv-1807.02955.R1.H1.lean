import OMAReductions.R_arxiv_1807_02955_R1

/-!
# Step H1 of reduction R1 for arxiv-1807.02955

Credit: @bigdegenenergy

If `limsup |cos n|^(n^2) ≠ 1` then the irrationality measure of `π` is `2`.
* Dirichlet approximation gives `2 ∈ exponents π`.
* If some `μ > 2` were in the set, the good approximations `p / q` would give
  `|cos p|^(p^2) ≥ 1 - 13 c` with `c → 0`, so the limsup would be `1`.
-/

namespace OMA.P_arxiv_1807_02955_R1_H1

open Filter Topology

lemma abs_cos_eq (q : ℕ) (y : ℝ) : |Real.cos (q * Real.pi - y)| = |Real.cos y| := by
  rw [Real.cos_sub, Real.sin_nat_mul_pi, Real.cos_nat_mul_pi]
  simp [abs_mul]

lemma bounds (q : ℕ) (p : ℤ) (hq : 0 < q) (hx : |Real.pi - p / q| < 1) :
    (q : ℝ) < p ∧ (p : ℝ) < 5 * q := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have h3 := Real.pi_gt_three
  have h4 := Real.pi_lt_four
  rw [abs_lt] at hx
  obtain ⟨hx1, hx2⟩ := hx
  constructor
  · have : (1 : ℝ) < p / q := by linarith
    have := (lt_div_iff₀ hqR).mp this
    linarith
  · have : (p : ℝ) / q < 5 := by linarith
    have := (div_lt_iff₀ hqR).mp this
    linarith

lemma cos_bound (n q : ℕ) (hq : 0 < q) (c : ℝ) (hc1 : c ≤ 1)
    (hz : (q : ℝ) ^ 2 * |Real.pi - n / q| < c) (hn : (n : ℝ) < 5 * q) :
    1 - 13 * c ≤ |Real.cos (n : ℝ)| ^ (n ^ 2) := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  set x := Real.pi - n / q with hx
  set y := (q : ℝ) * x with hy
  have hny : (n : ℝ) = q * Real.pi - y := by
    rw [hy, hx]; field_simp; ring
  have hax := abs_nonneg x
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hc0 : 0 ≤ c := le_trans (by positivity) hz.le
  have hya : |y| ≤ (q : ℝ) ^ 2 * |x| := by
    rw [hy, abs_mul, abs_of_pos hqR]
    have hqq : (q : ℝ) ≤ (q : ℝ) ^ 2 := by nlinarith
    exact mul_le_mul_of_nonneg_right hqq hax
  have hz2 : ((q : ℝ) ^ 2 * |x|) ^ 2 ≤ c := by
    have h0 : 0 ≤ (q : ℝ) ^ 2 * |x| := by positivity
    nlinarith
  have hy2 : y ^ 2 ≤ c := by
    have : y ^ 2 = |y| ^ 2 := (sq_abs y).symm
    rw [this]
    have h1 : |y| ^ 2 ≤ ((q : ℝ) ^ 2 * |x|) ^ 2 := by
      have := abs_nonneg y
      nlinarith
    have h2 : ((q : ℝ) ^ 2 * |x|) ^ 2 ≤ (q : ℝ) ^ 2 * |x| := by
      have h0 : 0 ≤ (q : ℝ) ^ 2 * |x| := by positivity
      nlinarith
    nlinarith
  -- n^2 y^2 ≤ 25 q^2 y^2 = 25 q^4 x^2 ≤ 25 c
  have hny2 : (n : ℝ) ^ 2 * y ^ 2 ≤ 25 * c := by
    have e : (q : ℝ) ^ 2 * y ^ 2 = ((q : ℝ) ^ 2 * |x|) ^ 2 := by
      rw [hy]; rw [show ((q : ℝ) ^ 2 * |x|) ^ 2 = (q:ℝ) ^ 4 * |x| ^ 2 by ring, sq_abs]; ring
    have hn2 : (n : ℝ) ^ 2 ≤ 25 * (q : ℝ) ^ 2 := by nlinarith
    have := sq_nonneg y
    nlinarith
  rw [hny, abs_cos_eq]
  have hcos := Real.one_sub_sq_div_two_le_cos (x := y)
  have hcos' : 1 - y ^ 2 / 2 ≤ |Real.cos y| := le_trans hcos (le_abs_self _)
  have hnn : 0 ≤ 1 - y ^ 2 / 2 := by nlinarith
  have hpow : (1 - y ^ 2 / 2) ^ (n ^ 2) ≤ |Real.cos y| ^ (n ^ 2) :=
    pow_le_pow_left₀ hnn hcos' _
  have hb := one_add_mul_le_pow (a := -(y ^ 2 / 2)) (by nlinarith) (n ^ 2)
  push_cast at hb
  have : 1 + -(y ^ 2 / 2) = 1 - y ^ 2 / 2 := by ring
  rw [this] at hb
  nlinarith

end OMA.P_arxiv_1807_02955_R1_H1

open Filter Topology OMA.P_arxiv_1807_02955_R1_H1 in
theorem OMA.solution : OMA.R_arxiv_1807_02955_R1.H1 := by
  intro hL
  unfold OMA.S_arxiv_1807_02955.irrationalityMeasure
  apply IsGreatest.csSup_eq
  constructor
  · simp only [OMA.S_arxiv_1807_02955.exponents, Set.mem_setOf_eq]
    have h := Real.infinite_rat_abs_sub_lt_one_div_den_sq_of_irrational irrational_pi
    have hinj : Set.InjOn (fun r : ℚ => (r.num, r.den)) {q : ℚ | |Real.pi - q| < 1 / (q.den : ℝ) ^ 2} := by
      intro a _ b _ hab
      simp only [Prod.mk.injEq] at hab
      exact Rat.ext hab.1 hab.2
    refine (h.image hinj).mono ?_
    rintro _ ⟨r, hr, rfl⟩
    simp only [Set.mem_setOf_eq] at hr ⊢
    have hc : ((r.num : ℝ) / (r.den : ℝ)) = (r : ℝ) := (Rat.cast_def r).symm
    rw [hc, Real.rpow_two]
    refine ⟨r.den_pos, ?_, hr⟩
    exact abs_pos.mpr (sub_ne_zero.mpr (irrational_pi.ne_rat r))
  · intro μ hμ
    by_contra hlt
    push_neg at hlt
    apply hL
    simp only [OMA.S_arxiv_1807_02955.exponents, Set.mem_setOf_eq] at hμ
    have hμ0 : 0 ≤ μ := by linarith
    -- step 1: arbitrarily large denominators
    have step1 : ∀ M : ℕ, ∃ pq : ℤ × ℕ, (0 < pq.2 ∧ 0 < |Real.pi - (pq.1 : ℝ) / (pq.2 : ℝ)| ∧
        |Real.pi - (pq.1 : ℝ) / (pq.2 : ℝ)| < 1 / (pq.2 : ℝ) ^ μ) ∧ M < pq.2 := by
      intro M
      by_contra hcon
      push_neg at hcon
      apply hμ
      apply ((Set.finite_Icc (0 : ℤ) (5 * M)).prod (Set.finite_Iic M)).subset
      rintro ⟨p, q⟩ ⟨hq, _, hlt'⟩
      have hqM := hcon (p, q) ⟨hq, ‹_›, hlt'⟩
      simp only at hqM hq hlt'
      have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq
      have h1 : 1 / (q : ℝ) ^ μ ≤ 1 := by
        rw [div_le_one (by positivity)]
        exact Real.one_le_rpow hqR hμ0
      obtain ⟨hb1, hb2⟩ := bounds q p hq (lt_of_lt_of_le hlt' h1)
      have hqM' : (q : ℝ) ≤ M := by exact_mod_cast hqM
      have hp0 : (0 : ℤ) ≤ p := by
        have : (0 : ℝ) ≤ p := by linarith
        exact_mod_cast this
      have hp5 : p ≤ 5 * (M : ℤ) := by
        have : (p : ℝ) ≤ 5 * (M : ℝ) := by linarith
        exact_mod_cast this
      exact ⟨⟨hp0, hp5⟩, hqM⟩
    set f := fun n : ℕ => |Real.cos (n : ℝ)| ^ (n ^ 2) with hf
    have h0 : ∀ n, 0 ≤ f n := fun n => pow_nonneg (abs_nonneg _) _
    have h1 : ∀ n, f n ≤ 1 := fun n => pow_le_one₀ (abs_nonneg _) (Real.abs_cos_le_one _)
    apply le_antisymm
    · exact Filter.limsup_le_of_le (isCoboundedUnder_le_of_le atTop (fun n => h0 n))
        (Eventually.of_forall h1)
    · apply le_of_forall_sub_le
      intro ε hε
      apply Filter.le_limsup_of_frequently_le _ (isBoundedUnder_of ⟨1, h1⟩)
      rw [Filter.frequently_atTop]
      intro N
      set c := min (1 / 2 : ℝ) (ε / 13) with hcdef
      have hc : 0 < c := lt_min (by norm_num) (by linarith)
      have hc1 : c ≤ 1 := le_trans (min_le_left _ _) (by norm_num)
      have hcε : 13 * c ≤ ε := by
        have := min_le_right (1 / 2 : ℝ) (ε / 13); linarith
      have ht : Tendsto (fun n : ℕ => (n : ℝ) ^ (-(μ - 2))) atTop (𝓝 0) :=
        (tendsto_rpow_neg_atTop (by linarith)).comp tendsto_natCast_atTop_atTop
      obtain ⟨M, hM⟩ := eventually_atTop.mp
        ((ht.eventually (gt_mem_nhds hc)).and (eventually_ge_atTop (N + 1)))
      obtain ⟨⟨p, q⟩, ⟨hq, _, hlt'⟩, hqM⟩ := step1 M
      simp only at hq hlt' hqM
      obtain ⟨hMq, hNq⟩ := hM q hqM.le
      have hqpos : (0 : ℝ) < q := by exact_mod_cast hq
      have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
      have he : (q : ℝ) ^ 2 * (1 / (q : ℝ) ^ μ) = (q : ℝ) ^ (-(μ - 2)) := by
        rw [one_div, ← Real.rpow_neg hqpos.le, ← Real.rpow_two, ← Real.rpow_add hqpos]
        congr 1; ring
      have hz : (q : ℝ) ^ 2 * |Real.pi - p / q| < c := by
        calc (q : ℝ) ^ 2 * |Real.pi - p / q| < (q : ℝ) ^ 2 * (1 / (q : ℝ) ^ μ) :=
              mul_lt_mul_of_pos_left hlt' (by positivity)
          _ = (q : ℝ) ^ (-(μ - 2)) := he
          _ < c := hMq
      have hx1 : |Real.pi - p / q| < 1 := by
        have hq2 : (1 : ℝ) ≤ (q : ℝ) ^ 2 := by nlinarith
        have := abs_nonneg (Real.pi - p / q)
        nlinarith
      obtain ⟨hb1, hb2⟩ := bounds q p hq hx1
      have hp0 : (0 : ℤ) ≤ p := by
        have : (0 : ℝ) ≤ p := by linarith
        exact_mod_cast this
      lift p to ℕ using hp0
      push_cast at hz hb1 hb2
      refine ⟨p, ?_, ?_⟩
      · have : q < p := by exact_mod_cast hb1
        omega
      · have := cos_bound p q hq c hc1 hz hb2
        simp only [hf]
        linarith
