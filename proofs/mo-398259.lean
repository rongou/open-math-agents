import OMAStatements.S_mo_398259

open OMA.S_mo_398259

private lemma nat_cast_ne_add_half (n m : ℕ) : (n : ℝ) ≠ (m : ℝ) + 1 / 2 := by
  intro h
  have h2 : (2 * n : ℝ) = (2 * m + 1 : ℝ) := by linarith
  have h3 : 2 * n = 2 * m + 1 := by exact_mod_cast h2
  omega

private lemma loopConcat_isDirectedLoop (γ₁ γ₂ : {γ // IsDirectedLoop γ}) :
    IsDirectedLoop (loopConcat γ₁.1 γ₂.1) := by
  rcases γ₁.2 with ⟨hc₁, hm₁, h0₁, n₁, h1₁⟩
  rcases γ₂.2 with ⟨hc₂, hm₂, h0₂, n₂, h1₂⟩
  refine ⟨?_, ?_, ?_, n₁ + n₂, ?_⟩
  · -- Continuity of loopConcat
    have hcont : Continuous (fun t : Set.Icc (0 : ℝ) 1 =>
        if (t : ℝ) ≤ 1 / 2 then
          γ₁.1 ⟨min (2 * (t : ℝ)) 1, ⟨le_min (by linarith [t.2.1]) (by norm_num), min_le_right _ _⟩⟩
        else
          γ₁.1 ⟨1, by norm_num⟩ +
            γ₂.1 ⟨max (2 * (t : ℝ) - 1) 0, ⟨le_max_right _ _, max_le (by linarith [t.2.2]) (by norm_num)⟩⟩) := by
      refine Continuous.if_le ?_ ?_ continuous_subtype_val continuous_const ?_
      · exact hc₁.comp (Continuous.subtype_mk (Continuous.min (continuous_const.mul continuous_subtype_val) continuous_const) _)
      · exact continuous_const.add (hc₂.comp (Continuous.subtype_mk (Continuous.max ((continuous_const.mul continuous_subtype_val).sub continuous_const) continuous_const) _))
      · intro t ht
        have h1 : (⟨min (2 * (t : ℝ)) 1, ⟨le_min (by linarith [t.2.1]) (by norm_num), min_le_right _ _⟩⟩ : Set.Icc (0 : ℝ) 1) = ⟨1, by norm_num⟩ := by
          ext; simp [ht]
        have h2 : (⟨max (2 * (t : ℝ) - 1) 0, ⟨le_max_right _ _, max_le (by linarith [t.2.2]) (by norm_num)⟩⟩ : Set.Icc (0 : ℝ) 1) = ⟨0, by norm_num⟩ := by
          ext; simp [ht]
        rw [h1, h2, h0₂, add_zero]
    refine hcont.congr (fun t => ?_)
    unfold loopConcat
    split_ifs with h
    · apply congrArg γ₁.1
      ext
      exact min_eq_left (by linarith)
    · congr 1
      apply congrArg γ₂.1
      ext
      exact max_eq_left (by linarith)
  · -- Monotonicity of loopConcat
    intro t₁ t₂ ht
    unfold loopConcat
    split_ifs with h₁ h₂
    · exact hm₁ (show (2 * (t₁ : ℝ)) ≤ 2 * (t₂ : ℝ) by linarith [show (t₁ : ℝ) ≤ t₂ from ht])
    · have hle1 : γ₁.1 ⟨2 * (t₁ : ℝ), ⟨by linarith [t₁.2.1], by linarith⟩⟩ ≤ γ₁.1 ⟨1, by norm_num⟩ :=
        hm₁ (show 2 * (t₁ : ℝ) ≤ 1 by linarith)
      have hge0 : γ₂.1 ⟨0, by norm_num⟩ ≤ γ₂.1 ⟨2 * (t₂ : ℝ) - 1, ⟨by linarith, by linarith [t₂.2.2]⟩⟩ :=
        hm₂ (show (0 : ℝ) ≤ 2 * (t₂ : ℝ) - 1 by linarith)
      linarith
    · exfalso
      have : (t₁ : ℝ) ≤ t₂ := ht
      linarith
    · have hle : γ₂.1 ⟨2 * (t₁ : ℝ) - 1, ⟨by linarith, by linarith [t₁.2.2]⟩⟩ ≤
          γ₂.1 ⟨2 * (t₂ : ℝ) - 1, ⟨by linarith, by linarith [t₂.2.2]⟩⟩ :=
        hm₂ (show 2 * (t₁ : ℝ) - 1 ≤ 2 * (t₂ : ℝ) - 1 by linarith [show (t₁ : ℝ) ≤ t₂ from ht])
      linarith
  · -- Value at 0
    unfold loopConcat
    rw [dif_pos (by norm_num)]
    convert h0₁ using 2
    ext; norm_num
  · -- Value at 1
    unfold loopConcat
    rw [dif_neg (by norm_num)]
    have h2 : (⟨2 * (1 : ℝ) - 1, ⟨by norm_num, by norm_num⟩⟩ : Set.Icc (0 : ℝ) 1) = ⟨1, by norm_num⟩ := by
      ext; norm_num
    rw [h2, h1₁, h1₂]
    push_cast
    rfl

theorem OMA.solution : type_of% @OMA.S_mo_398259.main := by
  let w : {γ // IsDirectedLoop γ} → ℕ := fun γ => Classical.choose γ.2.2.2.2
  have hw : ∀ γ : {γ // IsDirectedLoop γ}, γ.1 ⟨1, by norm_num⟩ = (w γ : ℝ) :=
    fun γ => Classical.choose_spec γ.2.2.2.2
  refine ⟨w, ?_, ?_, ?_, ?_⟩
  · -- DirectedHomotopic ↔ w γ₁ = w γ₂
    intro γ₁ γ₂
    constructor
    · rintro ⟨H, hHcont, hHloop, hH0, hH1⟩
      by_contra hne
      let f : Set.Icc (0 : ℝ) 1 → ℝ := fun s => H (s, ⟨1, by norm_num⟩)
      have hfcont : Continuous f := hHcont.comp (continuous_id.prodMk continuous_const)
      have hconn : IsPreconnected (Set.range f) := by
        rw [← Set.image_univ]
        exact isPreconnected_univ.image f hfcont.continuousOn
      have hf0 : f ⟨0, by norm_num⟩ = (w γ₁ : ℝ) := by
        dsimp only [f]
        rw [hH0, hw γ₁]
      have hf1 : f ⟨1, by norm_num⟩ = (w γ₂ : ℝ) := by
        dsimp only [f]
        rw [hH1, hw γ₂]
      have h0mem : (w γ₁ : ℝ) ∈ Set.range f := ⟨⟨0, by norm_num⟩, hf0⟩
      have h1mem : (w γ₂ : ℝ) ∈ Set.range f := ⟨⟨1, by norm_num⟩, hf1⟩
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hltR : (w γ₁ : ℝ) + 1 ≤ (w γ₂ : ℝ) := by exact_mod_cast hlt
        have hmem : (w γ₁ : ℝ) + 1 / 2 ∈ Set.range f :=
          hconn.Icc_subset h0mem h1mem ⟨by linarith, by linarith⟩
        rcases hmem with ⟨s, hs⟩
        rcases (hHloop s).2.2.2 with ⟨n, hn⟩
        exact nat_cast_ne_add_half n (w γ₁) (hn.symm.trans hs)
      · have hgtR : (w γ₂ : ℝ) + 1 ≤ (w γ₁ : ℝ) := by exact_mod_cast hgt
        have hmem : (w γ₂ : ℝ) + 1 / 2 ∈ Set.range f :=
          hconn.Icc_subset h1mem h0mem ⟨by linarith, by linarith⟩
        rcases hmem with ⟨s, hs⟩
        rcases (hHloop s).2.2.2 with ⟨n, hn⟩
        exact nat_cast_ne_add_half n (w γ₂) (hn.symm.trans hs)
    · intro hweq
      refine ⟨fun p => (1 - (p.1 : ℝ)) * γ₁.1 p.2 + (p.1 : ℝ) * γ₂.1 p.2, ?_, ?_, ?_, ?_⟩
      · exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
          (γ₁.2.1.comp continuous_snd)).add
          ((continuous_subtype_val.comp continuous_fst).mul (γ₂.2.1.comp continuous_snd))
      · intro s
        refine ⟨?_, ?_, ?_, w γ₁, ?_⟩
        · dsimp only
          exact (continuous_const.mul γ₁.2.1).add (continuous_const.mul γ₂.2.1)
        · intro t₁ t₂ ht
          have h1 := γ₁.2.2.1 ht
          have h2 := γ₂.2.2.1 ht
          have hs0 : (0 : ℝ) ≤ s.1 := s.2.1
          have hs1 : (s.1 : ℝ) ≤ 1 := s.2.2
          nlinarith
        · dsimp only
          rw [γ₁.2.2.2.1, γ₂.2.2.2.1]
          ring
        · dsimp only
          rw [hw γ₁, hw γ₂, hweq]
          ring
      · intro t; simp
      · intro t; simp
  · -- Surjectivity onto ℕ
    intro n
    have hloop : IsDirectedLoop (fun t : Set.Icc (0 : ℝ) 1 => (n : ℝ) * (t : ℝ)) := by
      refine ⟨continuous_const.mul continuous_subtype_val, ?_, by simp, n, by simp⟩
      intro t₁ t₂ ht
      exact mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg n)
    refine ⟨⟨fun t => (n : ℝ) * (t : ℝ), hloop⟩, ?_⟩
    have hspec := hw ⟨fun t => (n : ℝ) * (t : ℝ), hloop⟩
    simp at hspec
    exact_mod_cast hspec.symm
  · -- Constant loop has winding number 0
    have h0 : IsDirectedLoop (fun _ : Set.Icc (0 : ℝ) 1 => (0 : ℝ)) :=
      ⟨continuous_const, fun _ _ _ => le_refl 0, rfl, 0, by simp⟩
    refine ⟨h0, ?_⟩
    have hspec := hw ⟨fun _ => 0, h0⟩
    simp at hspec
    exact_mod_cast hspec.symm
  · -- Concatenation adds winding numbers
    intro γ₁ γ₂
    have hc := loopConcat_isDirectedLoop γ₁ γ₂
    refine ⟨hc, ?_⟩
    have hspec := hw ⟨loopConcat γ₁.1 γ₂.1, hc⟩
    have hval : loopConcat γ₁.1 γ₂.1 ⟨1, by norm_num⟩ = (w γ₁ : ℝ) + (w γ₂ : ℝ) := by
      unfold loopConcat
      rw [dif_neg (by norm_num)]
      have h2 : (⟨2 * (1 : ℝ) - 1, ⟨by norm_num, by norm_num⟩⟩ : Set.Icc (0 : ℝ) 1) = ⟨1, by norm_num⟩ := by
        ext; norm_num
      rw [h2, hw γ₁, hw γ₂]
    have heq : ((w ⟨loopConcat γ₁.1 γ₂.1, hc⟩ : ℕ) : ℝ) = ((w γ₁ + w γ₂ : ℕ) : ℝ) := by
      push_cast
      linarith
    exact_mod_cast heq
