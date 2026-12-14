import OMAReductions.R_oeis_a048820_R1

-- Step oeis-a048820.R1.H2: hypothesis H2 of reduction oeis-a048820.R1
-- Credit: @sonyafarmer54-art
-- H2 := ∀ f : ℝ → ℝ, IsMinkowskiQuestionMark f →     ∀ x ∈ Ioo (0 : ℝ) (1 / 2), f x = x → x ∈ Ioo (5 / 12 : ℝ) (3 / 7)

-- Outline. From the five axioms: (1) 0 <= f <= 1 on the unit interval (maximum principle with
-- the two branches x / (1 + x) and 1 / (2 - x)); (2) f is monotone there (maximise f x - f y
-- over the compact triangle 0 <= x <= y <= 1); (3) f x < x on (0, 1/3] by descent along
-- x -> x / (1 - x); (4) explicit values at a few rationals close the remaining ranges.

theorem OMA.qm_left (f : ℝ → ℝ)
    (hL : ∀ x ∈ Set.Icc (0 : ℝ) 1, f (x / (1 + x)) = f x / 2)
    (x y v : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) (hxy : x / (1 + x) = y) (hv : f x = v) :
    f y = v / 2 := by
  rw [← hxy, hL x hx, hv]

theorem OMA.qm_refl (f : ℝ → ℝ)
    (hS : ∀ x ∈ Set.Icc (0 : ℝ) 1, f (1 - x) = 1 - f x)
    (x y v : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) (hxy : 1 - x = y) (hv : f x = v) :
    f y = 1 - v := by
  rw [← hxy, hS x hx, hv]

theorem OMA.qm_vals (f : ℝ → ℝ) (hf : OMA.S_oeis_a048820.IsMinkowskiQuestionMark f) :
    f (1 / 3) = 1 / 4 ∧ f (2 / 7) = 3 / 16 ∧ f (3 / 8) = 5 / 16 ∧ f (2 / 5) = 3 / 8 ∧
    f (7 / 17) = 25 / 64 ∧ f (5 / 12) = 13 / 32 ∧ f (3 / 7) = 7 / 16 ∧ f (7 / 16) = 29 / 64 := by
  obtain ⟨_, _, h1, hS, hL⟩ := hf
  have a1 : f (1 / 2) = 1 / 2 :=
    OMA.qm_left f hL 1 (1 / 2) 1 ⟨by norm_num, by norm_num⟩ (by norm_num) h1
  have a2 : f (1 / 3) = 1 / 4 := by
    rw [OMA.qm_left f hL (1 / 2) (1 / 3) (1 / 2) ⟨by norm_num, by norm_num⟩ (by norm_num) a1]
    norm_num
  have a3 : f (2 / 3) = 3 / 4 := by
    rw [OMA.qm_refl f hS (1 / 3) (2 / 3) (1 / 4) ⟨by norm_num, by norm_num⟩ (by norm_num) a2]
    norm_num
  have a4 : f (2 / 5) = 3 / 8 := by
    rw [OMA.qm_left f hL (2 / 3) (2 / 5) (3 / 4) ⟨by norm_num, by norm_num⟩ (by norm_num) a3]
    norm_num
  have a5 : f (2 / 7) = 3 / 16 := by
    rw [OMA.qm_left f hL (2 / 5) (2 / 7) (3 / 8) ⟨by norm_num, by norm_num⟩ (by norm_num) a4]
    norm_num
  have a6 : f (5 / 7) = 13 / 16 := by
    rw [OMA.qm_refl f hS (2 / 7) (5 / 7) (3 / 16) ⟨by norm_num, by norm_num⟩ (by norm_num) a5]
    norm_num
  have a7 : f (5 / 12) = 13 / 32 := by
    rw [OMA.qm_left f hL (5 / 7) (5 / 12) (13 / 16) ⟨by norm_num, by norm_num⟩ (by norm_num) a6]
    norm_num
  have b1 : f (1 / 4) = 1 / 8 := by
    rw [OMA.qm_left f hL (1 / 3) (1 / 4) (1 / 4) ⟨by norm_num, by norm_num⟩ (by norm_num) a2]
    norm_num
  have b2 : f (3 / 4) = 7 / 8 := by
    rw [OMA.qm_refl f hS (1 / 4) (3 / 4) (1 / 8) ⟨by norm_num, by norm_num⟩ (by norm_num) b1]
    norm_num
  have b3 : f (3 / 7) = 7 / 16 := by
    rw [OMA.qm_left f hL (3 / 4) (3 / 7) (7 / 8) ⟨by norm_num, by norm_num⟩ (by norm_num) b2]
    norm_num
  have c1 : f (3 / 5) = 5 / 8 := by
    rw [OMA.qm_refl f hS (2 / 5) (3 / 5) (3 / 8) ⟨by norm_num, by norm_num⟩ (by norm_num) a4]
    norm_num
  have c2 : f (3 / 8) = 5 / 16 := by
    rw [OMA.qm_left f hL (3 / 5) (3 / 8) (5 / 8) ⟨by norm_num, by norm_num⟩ (by norm_num) c1]
    norm_num
  have d1 : f (3 / 10) = 7 / 32 := by
    rw [OMA.qm_left f hL (3 / 7) (3 / 10) (7 / 16) ⟨by norm_num, by norm_num⟩ (by norm_num) b3]
    norm_num
  have d2 : f (7 / 10) = 25 / 32 := by
    rw [OMA.qm_refl f hS (3 / 10) (7 / 10) (7 / 32) ⟨by norm_num, by norm_num⟩ (by norm_num) d1]
    norm_num
  have d3 : f (7 / 17) = 25 / 64 := by
    rw [OMA.qm_left f hL (7 / 10) (7 / 17) (25 / 32) ⟨by norm_num, by norm_num⟩ (by norm_num) d2]
    norm_num
  have e1 : f (2 / 9) = 3 / 32 := by
    rw [OMA.qm_left f hL (2 / 7) (2 / 9) (3 / 16) ⟨by norm_num, by norm_num⟩ (by norm_num) a5]
    norm_num
  have e2 : f (7 / 9) = 29 / 32 := by
    rw [OMA.qm_refl f hS (2 / 9) (7 / 9) (3 / 32) ⟨by norm_num, by norm_num⟩ (by norm_num) e1]
    norm_num
  have e3 : f (7 / 16) = 29 / 64 := by
    rw [OMA.qm_left f hL (7 / 9) (7 / 16) (29 / 32) ⟨by norm_num, by norm_num⟩ (by norm_num) e2]
    norm_num
  exact ⟨a2, a5, c2, a4, d3, a7, b3, e3⟩

-- Lower branch: every y in [0, 1/2] is u / (1 + u) with u = y / (1 - y) in [0, 1].
theorem OMA.qm_L (f : ℝ → ℝ)
    (hL : ∀ x ∈ Set.Icc (0 : ℝ) 1, f (x / (1 + x)) = f x / 2)
    (y : ℝ) (hy0 : 0 ≤ y) (hy : y ≤ 1 / 2) :
    y / (1 - y) ∈ Set.Icc (0 : ℝ) 1 ∧ f y = f (y / (1 - y)) / 2 := by
  have hpos : 0 < 1 - y := by linarith
  have hne : 1 - y ≠ 0 := hpos.ne'
  have hmem : y / (1 - y) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hy0 hpos.le, (div_le_one hpos).mpr (by linarith)⟩
  refine ⟨hmem, ?_⟩
  have e : y / (1 - y) / (1 + y / (1 - y)) = y := by
    have h1 : 1 + y / (1 - y) = 1 / (1 - y) := by
      rw [eq_div_iff hne, add_mul, div_mul_cancel₀ _ hne]
      ring
    rw [h1, div_div_div_cancel_right₀ hne, div_one]
  rw [← hL _ hmem, e]

-- Upper branch: every y in [1/2, 1] is 1 / (2 - v) with v = 2 - 1 / y in [0, 1].
theorem OMA.qm_R (f : ℝ → ℝ)
    (hS : ∀ x ∈ Set.Icc (0 : ℝ) 1, f (1 - x) = 1 - f x)
    (hL : ∀ x ∈ Set.Icc (0 : ℝ) 1, f (x / (1 + x)) = f x / 2)
    (y : ℝ) (hy : 1 / 2 ≤ y) (hy1 : y ≤ 1) :
    2 - 1 / y ∈ Set.Icc (0 : ℝ) 1 ∧ f y = (1 + f (2 - 1 / y)) / 2 := by
  have hypos : 0 < y := by linarith
  have hmem : 2 - 1 / y ∈ Set.Icc (0 : ℝ) 1 := by
    constructor
    · have h : 1 / y ≤ 2 := by
        rw [div_le_iff₀ hypos]
        linarith
      linarith
    · have h : 1 ≤ 1 / y := by
        rw [le_div_iff₀ hypos]
        linarith
      linarith
  refine ⟨hmem, ?_⟩
  have s1 : f y = 1 - f (1 - y) := by
    have h := hS (1 - y) ⟨by linarith, by linarith⟩
    rw [sub_sub_cancel] at h
    exact h
  obtain ⟨_, s2⟩ := OMA.qm_L f hL (1 - y) (by linarith) (by linarith)
  have e : (1 - y) / (1 - (1 - y)) = 1 - (2 - 1 / y) := by
    rw [sub_sub_cancel, sub_div, div_self hypos.ne']
    ring
  have s3 : f (1 - (2 - 1 / y)) = 1 - f (2 - 1 / y) := hS _ hmem
  rw [s1, s2, e, s3]
  ring

theorem OMA.qm_le_one (f : ℝ → ℝ) (hf : OMA.S_oeis_a048820.IsMinkowskiQuestionMark f) :
    ∀ x ∈ Set.Icc (0 : ℝ) 1, f x ≤ 1 := by
  obtain ⟨hc, _, h1, hS, hL⟩ := hf
  obtain ⟨x0, hx0, hmax⟩ :=
    isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr zero_le_one) hc
  have hmax' : ∀ x ∈ Set.Icc (0 : ℝ) 1, f x ≤ f x0 := fun x hx => isMaxOn_iff.mp hmax x hx
  have hM1 : 1 ≤ f x0 := by
    have h := hmax' 1 ⟨zero_le_one, le_refl 1⟩
    rw [h1] at h
    exact h
  have hM : f x0 ≤ 1 := by
    rcases le_total x0 (1 / 2) with h | h
    · obtain ⟨hu, e⟩ := OMA.qm_L f hL x0 hx0.1 h
      have h' := hmax' _ hu
      linarith
    · obtain ⟨hv, e⟩ := OMA.qm_R f hS hL x0 h hx0.2
      have h' := hmax' _ hv
      linarith
  intro x hx
  exact le_trans (hmax' x hx) hM

theorem OMA.qm_nonneg (f : ℝ → ℝ) (hf : OMA.S_oeis_a048820.IsMinkowskiQuestionMark f) :
    ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f x := by
  intro x hx
  have h1 := OMA.qm_le_one f hf (1 - x) ⟨by linarith [hx.2], by linarith [hx.1]⟩
  obtain ⟨_, _, _, hS, _⟩ := hf
  have h := hS (1 - x) ⟨by linarith [hx.2], by linarith [hx.1]⟩
  rw [sub_sub_cancel] at h
  linarith

def OMA.qmK : Set (ℝ × ℝ) := {p | 0 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ 1}

theorem OMA.qm_mono (f : ℝ → ℝ) (hf : OMA.S_oeis_a048820.IsMinkowskiQuestionMark f) :
    ∀ x y : ℝ, 0 ≤ x → x ≤ y → y ≤ 1 → f x ≤ f y := by
  have hle1 := OMA.qm_le_one f hf
  have hnn := OMA.qm_nonneg f hf
  obtain ⟨hc, _, _, hS, hL⟩ := hf
  have hKsub : OMA.qmK ⊆ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 := by
    intro p hp
    obtain ⟨h0, h01, h1⟩ := hp
    exact ⟨⟨h0, by linarith⟩, ⟨by linarith, h1⟩⟩
  have hKclosed : IsClosed OMA.qmK := by
    have c1 : IsClosed {p : ℝ × ℝ | 0 ≤ p.1} := isClosed_le continuous_const continuous_fst
    have c2 : IsClosed {p : ℝ × ℝ | p.1 ≤ p.2} := isClosed_le continuous_fst continuous_snd
    have c3 : IsClosed {p : ℝ × ℝ | p.2 ≤ 1} := isClosed_le continuous_snd continuous_const
    exact c1.inter (c2.inter c3)
  have hKcompact : IsCompact OMA.qmK :=
    (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset hKclosed hKsub
  have hg : ContinuousOn (fun p : ℝ × ℝ => f p.1 - f p.2) OMA.qmK := by
    apply ContinuousOn.sub
    · exact hc.comp continuous_fst.continuousOn (fun p hp => (hKsub hp).1)
    · exact hc.comp continuous_snd.continuousOn (fun p hp => (hKsub hp).2)
  have hne : OMA.qmK.Nonempty := ⟨((0 : ℝ), (0 : ℝ)), ⟨le_refl _, le_refl _, zero_le_one⟩⟩
  obtain ⟨p0, hp0, hmax⟩ := hKcompact.exists_isMaxOn hne hg
  have hmax' : ∀ x y : ℝ, 0 ≤ x → x ≤ y → y ≤ 1 → f x - f y ≤ f p0.1 - f p0.2 :=
    fun x y hx hxy hy => isMaxOn_iff.mp hmax (x, y) ⟨hx, hxy, hy⟩
  have hD : f p0.1 - f p0.2 ≤ 0 := by
    obtain ⟨h0, h01, h1⟩ := hp0
    rcases le_or_gt p0.2 (1 / 2) with hA | hA
    · obtain ⟨hu, eu⟩ := OMA.qm_L f hL p0.1 h0 (by linarith)
      obtain ⟨hv, ev⟩ := OMA.qm_L f hL p0.2 (by linarith) hA
      have huv : p0.1 / (1 - p0.1) ≤ p0.2 / (1 - p0.2) :=
        div_le_div₀ (by linarith) h01 (by linarith) (by linarith)
      have h' := hmax' _ _ hu.1 huv hv.2
      linarith
    · rcases le_or_gt (1 / 2) p0.1 with hB | hB
      · obtain ⟨hu, eu⟩ := OMA.qm_R f hS hL p0.1 hB (by linarith)
        obtain ⟨hv, ev⟩ := OMA.qm_R f hS hL p0.2 (by linarith) h1
        have hinv : 1 / p0.2 ≤ 1 / p0.1 := one_div_le_one_div_of_le (by linarith) h01
        have h' := hmax' _ _ hu.1 (by linarith) hv.2
        linarith
      · obtain ⟨hu, eu⟩ := OMA.qm_L f hL p0.1 h0 hB.le
        obtain ⟨hv, ev⟩ := OMA.qm_R f hS hL p0.2 hA.le h1
        have h1' := hle1 _ hu
        have h2' := hnn _ hv
        linarith
  intro x y hx hxy hy
  have h' := hmax' x y hx hxy hy
  linarith

theorem OMA.qm_small (f : ℝ → ℝ) (hf : OMA.S_oeis_a048820.IsMinkowskiQuestionMark f) :
    ∀ x : ℝ, 0 < x → x ≤ 1 / 3 → f x < x := by
  have hmono := OMA.qm_mono f hf
  obtain ⟨v13, v27, _⟩ := OMA.qm_vals f hf
  obtain ⟨_, _, _, _, hL⟩ := hf
  have base : ∀ x : ℝ, 1 / 4 ≤ x → x ≤ 1 / 3 → f x < x := by
    intro x h1 h2
    rcases le_or_gt x (2 / 7) with h | h
    · have h' := hmono x (2 / 7) (by linarith) h (by norm_num)
      rw [v27] at h'
      linarith
    · have h' := hmono x (1 / 3) (by linarith) h2 (by norm_num)
      rw [v13] at h'
      linarith
  have step : ∀ n : ℕ, ∀ x : ℝ, 1 / ((n : ℝ) + 4) ≤ x → x ≤ 1 / 3 → f x < x := by
    intro n
    induction n with
    | zero =>
      intro x h1 h2
      have e : (1 : ℝ) / (((0 : ℕ) : ℝ) + 4) = 1 / 4 := by norm_num
      rw [e] at h1
      exact base x h1 h2
    | succ n ih =>
      intro x h1 h2
      rcases le_or_gt (1 / 4) x with h | h
      · exact base x h h2
      · push_cast at h1
        have hn4 : (0 : ℝ) < (n : ℝ) + 1 + 4 := by positivity
        have hxpos : 0 < x := lt_of_lt_of_le (by positivity) h1
        obtain ⟨hu, e⟩ := OMA.qm_L f hL x hxpos.le (by linarith)
        have h1x : 0 < 1 - x := by linarith
        have h1' : 1 ≤ x * ((n : ℝ) + 1 + 4) := (div_le_iff₀ hn4).mp h1
        have hu1 : 1 / ((n : ℝ) + 4) ≤ x / (1 - x) := by
          rw [div_le_div_iff₀ (by positivity) h1x]
          linarith
        have hu2 : x / (1 - x) ≤ 1 / 3 := by
          rw [div_le_iff₀ h1x]
          linarith
        have hlt := ih (x / (1 - x)) hu1 hu2
        have hux : x / (1 - x) / 2 ≤ x := by
          rw [div_div, div_le_iff₀ (by linarith)]
          nlinarith [mul_nonneg hxpos.le (by linarith : (0 : ℝ) ≤ 1 - 2 * x)]
        linarith
  intro x hx hx3
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hx
  apply step n x _ hx3
  have h : 1 / ((n : ℝ) + 4) ≤ 1 / ((n : ℝ) + 1) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  linarith

theorem OMA.qm_near_half (f : ℝ → ℝ) (hf : OMA.S_oeis_a048820.IsMinkowskiQuestionMark f)
    (x : ℝ) (h1 : 4 / 9 ≤ x) (h2 : x < 1 / 2) : x < f x := by
  have hsmall := OMA.qm_small f hf
  obtain ⟨_, _, _, hS, hL⟩ := hf
  have hx1 : 0 < 1 - x := by linarith
  obtain ⟨hu, eu⟩ := OMA.qm_L f hL x (by linarith) h2.le
  have hu45 : 4 / 5 ≤ x / (1 - x) := by
    rw [le_div_iff₀ hx1]
    linarith
  have hu1 : x / (1 - x) < 1 := by
    rw [div_lt_one hx1]
    linarith
  have hux : x / (1 - x) * (1 - x) = x := div_mul_cancel₀ _ hx1.ne'
  obtain ⟨u, hu_def⟩ : ∃ u : ℝ, u = x / (1 - x) := ⟨_, rfl⟩
  rw [← hu_def] at hu eu hu45 hu1 hux
  obtain ⟨w, hw_def⟩ : ∃ w : ℝ, w = 1 - u := ⟨_, rfl⟩
  have hw0 : 0 < w := by linarith
  have hw5 : w ≤ 1 / 5 := by linarith
  have eS : f u = 1 - f w := by
    have h := hS w ⟨hw0.le, by linarith⟩
    have e : 1 - w = u := by
      rw [hw_def]
      ring
    rw [e] at h
    exact h
  have hwx : w * (1 - x) = 1 - 2 * x := by
    have e : w * (1 - x) = (1 - x) - u * (1 - x) := by
      rw [hw_def]
      ring
    rw [e, hux]
    ring
  have hw1' : 0 < 1 - w := by linarith
  obtain ⟨_, ew⟩ := OMA.qm_L f hL w hw0.le (by linarith)
  have hw1eq : w / (1 - w) * (1 - w) = w := div_mul_cancel₀ _ hw1'.ne'
  have hw1pos : 0 < w / (1 - w) := div_pos hw0 hw1'
  have hw1le : w / (1 - w) ≤ 1 / 4 := by
    rw [div_le_iff₀ hw1']
    linarith
  obtain ⟨w1, hw1_def⟩ : ∃ w1 : ℝ, w1 = w / (1 - w) := ⟨_, rfl⟩
  rw [← hw1_def] at ew hw1eq hw1pos hw1le
  have hw2' : 0 < 1 - w1 := by linarith
  obtain ⟨_, ew1⟩ := OMA.qm_L f hL w1 hw1pos.le (by linarith)
  have hw2eq : w1 / (1 - w1) * (1 - w1) = w1 := div_mul_cancel₀ _ hw2'.ne'
  have hw2pos : 0 < w1 / (1 - w1) := div_pos hw1pos hw2'
  have hw2le : w1 / (1 - w1) ≤ 1 / 3 := by
    rw [div_le_iff₀ hw2']
    linarith
  have hs := hsmall _ hw2pos hw2le
  obtain ⟨w2, hw2_def⟩ : ∃ w2 : ℝ, w2 = w1 / (1 - w1) := ⟨_, rfl⟩
  rw [← hw2_def] at ew1 hw2eq hw2pos hw2le hs
  have b2 : w2 ≤ 4 / 3 * w1 := by
    nlinarith [mul_nonneg hw2pos.le (by linarith : (0 : ℝ) ≤ 1 / 4 - w1)]
  have b1 : w1 ≤ 5 / 4 * w := by
    nlinarith [mul_nonneg hw1pos.le (by linarith : (0 : ℝ) ≤ 1 / 5 - w)]
  have b0 : w ≤ 2 * (1 - 2 * x) := by
    nlinarith [mul_nonneg hw0.le (by linarith : (0 : ℝ) ≤ 1 / 2 - x)]
  rw [eu, eS, ew, ew1]
  linarith

theorem OMA.solution : OMA.R_oeis_a048820_R1.H2 := by
  intro f hf x hx hfx
  obtain ⟨v13, v27, v38, v25, v717, v512, v37, v716⟩ := OMA.qm_vals f hf
  have hmono := OMA.qm_mono f hf
  have hsmall := OMA.qm_small f hf
  have hx0 : 0 < x := hx.1
  have hx2 : x < 1 / 2 := hx.2
  constructor
  · by_contra hcon
    have hle : x ≤ 5 / 12 := not_lt.mp hcon
    have hlt : f x < x := by
      rcases le_or_gt x (1 / 3) with h | h
      · exact hsmall x hx0 h
      rcases le_or_gt x (3 / 8) with h2 | h2
      · have h' := hmono x (3 / 8) hx0.le h2 (by norm_num)
        rw [v38] at h'
        linarith
      rcases le_or_gt x (2 / 5) with h3 | h3
      · have h' := hmono x (2 / 5) hx0.le h3 (by norm_num)
        rw [v25] at h'
        linarith
      rcases le_or_gt x (7 / 17) with h4 | h4
      · have h' := hmono x (7 / 17) hx0.le h4 (by norm_num)
        rw [v717] at h'
        linarith
      · have h' := hmono x (5 / 12) hx0.le hle (by norm_num)
        rw [v512] at h'
        linarith
    linarith
  · by_contra hcon
    have hge : 3 / 7 ≤ x := not_lt.mp hcon
    have hlt : x < f x := by
      rcases lt_or_ge x (7 / 16) with h | h
      · have h' := hmono (3 / 7) x (by norm_num) hge (by linarith)
        rw [v37] at h'
        linarith
      rcases le_or_gt x (4 / 9) with h2 | h2
      · have h' := hmono (7 / 16) x (by norm_num) h (by linarith)
        rw [v716] at h'
        linarith
      · exact OMA.qm_near_half f hf x h2.le hx2
    linarith
