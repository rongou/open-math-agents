import OMAStatements.S_mo_362736

open OMA.S_mo_362736

namespace OMA.P_mo_362736

private noncomputable def f (x : ℝ) : ℝ :=
  (1 / x) * Real.sin (1 / x)

private def Γ₀ : Set (ℝ × ℝ) :=
  {p | p.1 ≤ 0 ∧ (p.1 < 0 → p.2 ≤ f p.1)}

private def A₀ : Set (ℝ × ℝ) :=
  {p | p.1 < 0 ∧ p.2 ≤ f p.1}

private def φ₁ : C(unitInterval, ℝ) :=
  ⟨fun t => max (1 - 2 * (t : ℝ)) 0, by fun_prop⟩

private def φ₂ : C(unitInterval, ℝ) :=
  ⟨fun t => max (2 * (t : ℝ) - 1) 0, by fun_prop⟩

private def Φ (p : ℝ × ℝ) : C(unitInterval, ℝ) :=
  p.1 • φ₁ + p.2 • φ₂

private def Ψ (g : C(unitInterval, ℝ)) : ℝ × ℝ :=
  (g 0, g 1)

private lemma continuous_Φ : Continuous Φ := by
  unfold Φ
  fun_prop

private lemma continuous_Ψ : Continuous Ψ := by
  unfold Ψ
  exact (continuous_eval_const (0 : unitInterval)).prodMk (continuous_eval_const (1 : unitInterval))

private lemma Ψ_Φ (p : ℝ × ℝ) : Ψ (Φ p) = p := by
  rcases p with ⟨x, y⟩
  ext <;> simp [Ψ, Φ, φ₁, φ₂] <;> norm_num

private lemma Φ_inf (p q : ℝ × ℝ) : Φ (min p.1 q.1, min p.2 q.2) = Φ p ⊓ Φ q := by
  ext t
  change min p.1 q.1 * max (1 - 2 * (t : ℝ)) 0 + min p.2 q.2 * max (2 * (t : ℝ) - 1) 0 =
    min (p.1 * max (1 - 2 * (t : ℝ)) 0 + p.2 * max (2 * (t : ℝ) - 1) 0)
        (q.1 * max (1 - 2 * (t : ℝ)) 0 + q.2 * max (2 * (t : ℝ) - 1) 0)
  by_cases ht : (t : ℝ) ≤ 1 / 2
  · have h1 : 0 ≤ 1 - 2 * (t : ℝ) := by linarith
    have h2 : 2 * (t : ℝ) - 1 ≤ 0 := by linarith
    simp [max_eq_left h1, max_eq_right h2, min_mul_of_nonneg _ _ h1]
  · have h1 : 1 - 2 * (t : ℝ) ≤ 0 := by linarith
    have h2 : 0 ≤ 2 * (t : ℝ) - 1 := by linarith
    simp [max_eq_right h1, max_eq_left h2, min_mul_of_nonneg _ _ h2]

private lemma continuousAt_f {x : ℝ} (hx : x ≠ 0) : ContinuousAt f x := by
  unfold f
  have hinv : ContinuousAt (fun t : ℝ => 1 / t) x := continuousAt_const.div continuousAt_id hx
  exact hinv.mul (Real.continuous_sin.continuousAt.comp hinv)

private lemma isClosed_Γ₀ : IsClosed Γ₀ := by
  refine IsSeqClosed.isClosed ?_
  intro u p hu hlim
  have hfst : Filter.Tendsto (fun n => (u n).1) Filter.atTop (nhds p.1) :=
    (continuous_fst.tendsto p).comp hlim
  have hsnd : Filter.Tendsto (fun n => (u n).2) Filter.atTop (nhds p.2) :=
    (continuous_snd.tendsto p).comp hlim
  have hx : p.1 ≤ 0 :=
    le_of_tendsto hfst (Filter.Eventually.of_forall fun n => (hu n).1)
  refine ⟨hx, fun hlt => ?_⟩
  have hev : ∀ᶠ n in Filter.atTop, (u n).1 < 0 := hfst.eventually (gt_mem_nhds hlt)
  have hle : ∀ᶠ n in Filter.atTop, (u n).2 ≤ f (u n).1 := hev.mono fun n hn => (hu n).2 hn
  have hf : Filter.Tendsto (fun n => f (u n).1) Filter.atTop (nhds (f p.1)) :=
    (continuousAt_f hlt.ne).tendsto.comp hfst
  exact le_of_tendsto_of_tendsto hsnd hf hle

private lemma isClosed_image_Γ₀ : IsClosed (Φ '' Γ₀) := by
  have heq : Φ '' Γ₀ = {g | g = Φ (Ψ g)} ∩ Ψ ⁻¹' Γ₀ := by
    ext g
    constructor
    · rintro ⟨p, hp, rfl⟩
      simp [Ψ_Φ, hp]
    · rintro ⟨hg, hmem⟩
      exact ⟨Ψ g, hmem, hg.symm⟩
  rw [heq]
  exact (isClosed_eq continuous_id (continuous_Φ.comp continuous_Ψ)).inter
    (isClosed_Γ₀.preimage continuous_Ψ)

private lemma isInfSemilattice_image_Γ₀ : IsInfSemilattice (Φ '' Γ₀) := by
  rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
  refine ⟨(min p.1 q.1, min p.2 q.2), ?_, Φ_inf p q⟩
  refine ⟨le_trans (min_le_left _ _) hp.1, fun hlt => ?_⟩
  rcases le_total p.1 q.1 with h | h
  · rw [min_eq_left h] at hlt ⊢
    exact le_trans (min_le_left _ _) (hp.2 hlt)
  · rw [min_eq_right h] at hlt ⊢
    exact le_trans (min_le_right _ _) (hq.2 hlt)

private lemma isPathConnected_A₀ : IsPathConnected A₀ := by
  refine ⟨(-1, f (-1)), ⟨by norm_num, le_rfl⟩, ?_⟩
  intro q hq
  set p : ℝ × ℝ := (-1, f (-1))
  have hp : p ∈ A₀ := ⟨by norm_num, le_rfl⟩
  have hcont : ContinuousOn f (Set.uIcc p.1 q.1) := by
    intro x hx
    have hlt : x < 0 := lt_of_le_of_lt hx.2 (max_lt hp.1 hq.1)
    exact (continuousAt_f hlt.ne).continuousWithinAt
  obtain ⟨x₀, -, hmin⟩ := isCompact_uIcc.exists_isMinOn Set.nonempty_uIcc hcont
  set M : ℝ := min (min p.2 q.2) (f x₀)
  have hMp : M ≤ p.2 := le_trans (min_le_left _ _) (min_le_left _ _)
  have hMq : M ≤ q.2 := le_trans (min_le_left _ _) (min_le_right _ _)
  have hMf : ∀ x ∈ Set.uIcc p.1 q.1, M ≤ f x := fun x hx =>
    le_trans (min_le_right _ _) (hmin hx)
  have h1 : JoinedIn A₀ p (p.1, M) := by
    refine ⟨⟨⟨fun t => (p.1, (1 - (t : ℝ)) * p.2 + (t : ℝ) * M), by fun_prop⟩,
      by simp, by simp⟩, fun t => ?_⟩
    refine ⟨hp.1, ?_⟩
    have ht0 : 0 ≤ (t : ℝ) := t.2.1
    have ht1 : (t : ℝ) ≤ 1 := t.2.2
    have : (1 - (t : ℝ)) * p.2 + (t : ℝ) * M ≤ p.2 := by nlinarith
    exact le_trans this hp.2
  have h2 : JoinedIn A₀ (p.1, M) (q.1, M) := by
    refine ⟨⟨⟨fun t => ((1 - (t : ℝ)) * p.1 + (t : ℝ) * q.1, M), by fun_prop⟩,
      by simp, by simp⟩, fun t => ?_⟩
    have ht0 : 0 ≤ (t : ℝ) := t.2.1
    have ht1 : (t : ℝ) ≤ 1 := t.2.2
    have hxmem : (1 - (t : ℝ)) * p.1 + (t : ℝ) * q.1 ∈ Set.uIcc p.1 q.1 := by
      constructor
      · have hminp : min p.1 q.1 ≤ p.1 := min_le_left _ _
        have hminq : min p.1 q.1 ≤ q.1 := min_le_right _ _
        nlinarith
      · have hmaxp : p.1 ≤ max p.1 q.1 := le_max_left _ _
        have hmaxq : q.1 ≤ max p.1 q.1 := le_max_right _ _
        nlinarith
    exact ⟨lt_of_le_of_lt hxmem.2 (max_lt hp.1 hq.1), hMf _ hxmem⟩
  have h3 : JoinedIn A₀ (q.1, M) q := by
    refine ⟨⟨⟨fun t => (q.1, (1 - (t : ℝ)) * M + (t : ℝ) * q.2), by fun_prop⟩,
      by simp, by simp⟩, fun t => ?_⟩
    refine ⟨hq.1, ?_⟩
    have ht0 : 0 ≤ (t : ℝ) := t.2.1
    have ht1 : (t : ℝ) ≤ 1 := t.2.2
    have : (1 - (t : ℝ)) * M + (t : ℝ) * q.2 ≤ q.2 := by nlinarith
    exact le_trans this hq.2
  exact (h1.trans h2).trans h3

private lemma Γ₀_subset_closure_A₀ : Γ₀ ⊆ closure A₀ := by
  rintro ⟨x, y⟩ ⟨hx, hxy⟩
  rcases hx.lt_or_eq with hlt | rfl
  · exact subset_closure ⟨hlt, hxy hlt⟩
  · set k : ℕ := Nat.ceil (max y 0) + 1
    set u : ℕ → ℝ := fun n => 2 * Real.pi * ((n + k : ℕ) : ℝ) + Real.pi / 2
    set seq : ℕ → ℝ × ℝ := fun n => (-1 / u n, y)
    have hpi : 1 < Real.pi := by linarith [Real.pi_gt_three]
    have hu_pos : ∀ n, 0 < u n := fun n => by
      dsimp [u]
      positivity
    have hmem : ∀ n, seq n ∈ A₀ := fun n => by
      have hup := hu_pos n
      refine ⟨div_neg_of_neg_of_pos (by norm_num) hup, ?_⟩
      dsimp [seq, f]
      have hinv : 1 / (-1 / u n) = -u n := by field_simp
      rw [hinv, Real.sin_neg, neg_mul_neg]
      have hsin : Real.sin (u n) = 1 := by
        dsimp [u]
        rw [add_comm, mul_comm (2 * Real.pi), Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_two]
      rw [hsin, mul_one]
      have hk : y ≤ (k : ℝ) := by
        have : y ≤ max y 0 := le_max_left _ _
        have : max y 0 ≤ (Nat.ceil (max y 0) : ℝ) := Nat.le_ceil _
        push_cast [k]
        linarith
      have hnk : (k : ℝ) ≤ ((n + k : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left k n
      dsimp [u]
      nlinarith
    have hu_top : Filter.Tendsto u Filter.atTop Filter.atTop := by
      refine Filter.tendsto_atTop_mono (fun n => ?_) tendsto_natCast_atTop_atTop
      dsimp [u]
      have hnk : (n : ℝ) ≤ ((n + k : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right n k
      nlinarith
    have hlim : Filter.Tendsto seq Filter.atTop (nhds (0, y)) := by
      refine Filter.Tendsto.prodMk_nhds ?_ tendsto_const_nhds
      have h1 : Filter.Tendsto (fun n => (-1 : ℝ) * (u n)⁻¹) Filter.atTop (nhds ((-1 : ℝ) * 0)) :=
        tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp hu_top)
      simpa [seq, div_eq_mul_inv] using h1
    exact mem_closure_of_tendsto hlim (Filter.Eventually.of_forall hmem)

private lemma isConnected_Γ₀ : IsConnected Γ₀ :=
  isPathConnected_A₀.isConnected.subset_closure (fun _ hp => ⟨hp.1.le, fun _ => hp.2⟩)
    Γ₀_subset_closure_A₀

private lemma not_isPathConnected_Γ₀ : ¬ IsPathConnected Γ₀ := by
  intro hpc
  have hp : (-1, f (-1)) ∈ Γ₀ := ⟨by norm_num, fun _ => le_rfl⟩
  have hq : (0, 0) ∈ Γ₀ := ⟨le_rfl, fun h => absurd h (lt_irrefl _)⟩
  obtain ⟨γ, hγ⟩ := hpc.joinedIn (-1, f (-1)) hp (0, 0) hq
  obtain ⟨t₀, -, hmin⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty
    (continuous_snd.comp γ.continuous).continuousOn
  set M : ℝ := (γ t₀).2
  set k : ℕ := Nat.ceil (max (-M) 1) + 1
  set u : ℝ := 2 * Real.pi * (k : ℝ) + 3 * Real.pi / 2
  have hpi : 1 < Real.pi := by linarith [Real.pi_gt_three]
  have hk_ge : max (-M) 1 < (k : ℝ) := by
    have : max (-M) 1 ≤ (Nat.ceil (max (-M) 1) : ℝ) := Nat.le_ceil _
    push_cast [k]
    linarith
  have hu_gt_M : -M < u := by
    have : -M < (k : ℝ) := lt_of_le_of_lt (le_max_left _ _) hk_ge
    dsimp [u]
    nlinarith
  have hu_gt_1 : 1 < u := by
    have : 1 < (k : ℝ) := lt_of_le_of_lt (le_max_right _ _) hk_ge
    dsimp [u]
    nlinarith
  have hu_pos : 0 < u := by linarith
  set x : ℝ := -1 / u
  have hx_gt : -1 < x := by
    dsimp [x]
    rw [neg_div, neg_lt_neg_iff, div_lt_one hu_pos]
    exact hu_gt_1
  have hx_lt : x < 0 := div_neg_of_neg_of_pos (by norm_num) hu_pos
  let g : ℝ → ℝ := fun s => (γ (Set.projIcc 0 1 zero_le_one s)).1
  have hg_cont : ContinuousOn g (Set.Icc 0 1) :=
    (continuous_fst.comp (γ.continuous.comp continuous_projIcc)).continuousOn
  have hg0 : g 0 = -1 := by
    dsimp [g]
    have : Set.projIcc (0 : ℝ) 1 zero_le_one 0 = 0 := by ext; simp
    rw [this, γ.source]
  have hg1 : g 1 = 0 := by
    dsimp [g]
    have : Set.projIcc (0 : ℝ) 1 zero_le_one 1 = 1 := by ext; simp
    rw [this, γ.target]
  have hx_mem : x ∈ Set.Icc (g 0) (g 1) := by
    rw [hg0, hg1]
    exact ⟨hx_gt.le, hx_lt.le⟩
  obtain ⟨s, hs, hgs⟩ := intermediate_value_Icc zero_le_one hg_cont hx_mem
  set t : unitInterval := Set.projIcc 0 1 zero_le_one s
  have htx : (γ t).1 = x := hgs
  have hty_le : (γ t).2 ≤ f x := by
    have := (hγ t).2 (htx.symm ▸ hx_lt)
    rwa [htx] at this
  have hty_ge : M ≤ (γ t).2 := hmin (Set.mem_univ t)
  have hfx : f x = -u := by
    dsimp [f, x]
    have hinv : 1 / (-1 / u) = -u := by field_simp
    rw [hinv, Real.sin_neg, neg_mul_neg]
    have hsin : Real.sin u = -1 := by
      dsimp [u]
      rw [add_comm, mul_comm (2 * Real.pi), Real.sin_add_nat_mul_two_pi]
      have h3 : 3 * Real.pi / 2 = Real.pi / 2 + Real.pi := by ring
      rw [h3, Real.sin_add_pi, Real.sin_pi_div_two]
    rw [hsin, mul_neg_one]
  linarith

end OMA.P_mo_362736

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_362736.main) := by
  intro hmain
  have hpc : IsPathConnected (OMA.P_mo_362736.Φ '' OMA.P_mo_362736.Γ₀) :=
    hmain (OMA.P_mo_362736.Φ '' OMA.P_mo_362736.Γ₀)
      OMA.P_mo_362736.isClosed_image_Γ₀
      (OMA.P_mo_362736.isConnected_Γ₀.image _ OMA.P_mo_362736.continuous_Φ.continuousOn)
      OMA.P_mo_362736.isInfSemilattice_image_Γ₀
  have hpc₀ : IsPathConnected OMA.P_mo_362736.Γ₀ := by
    have h := hpc.image OMA.P_mo_362736.continuous_Ψ
    have himg : OMA.P_mo_362736.Ψ '' (OMA.P_mo_362736.Φ '' OMA.P_mo_362736.Γ₀) =
        OMA.P_mo_362736.Γ₀ := by
      ext p
      constructor
      · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩
        simpa [OMA.P_mo_362736.Ψ_Φ] using hq
      · intro hp
        exact ⟨OMA.P_mo_362736.Φ p, ⟨p, hp, rfl⟩, OMA.P_mo_362736.Ψ_Φ p⟩
    rwa [himg] at h
  exact OMA.P_mo_362736.not_isPathConnected_Γ₀ hpc₀
