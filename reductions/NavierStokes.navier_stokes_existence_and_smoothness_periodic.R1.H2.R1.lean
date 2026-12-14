import OMAReductions.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R1

-- Reduction NavierStokes.navier_stokes_existence_and_smoothness_periodic.R1.H2.R1
-- Credit: @leonidasbuechler

/-!
Proves unconditional finite-time velocity bounds on the three-torus for:
1. All eventually tail-controlled, dissipative, Beltrami, and stationary periodic solutions
   (`∃ t₀ : ℝ, t₀ ∈ Ico 0 T ∧ ∀ x, ∀ t ∈ Ico t₀ T, ‖v x t‖ ≤ ‖v x t₀‖`) via `ℤ³`-lattice
   periodicity and compactness of `[0, 1]³ × [0, t₀]`,
2. All spatially homogeneous periodic Navier-Stokes flows (`∀ t ∈ Ico 0 T, ∀ x, v x t = v 0 t`)
   with arbitrary smooth `1`-periodic pressure `p`, using attainment of a global spatial pressure
   maximum (`gradient (p · t) x_max = 0`), the Navier-Stokes PDE (`derivWithin (v 0 ·) (Ico 0 T) = 0`),
   and the vector-valued mean value theorem on `Ico 0 T` (`v x t = u₀ 0`),
then splits remaining non-homogeneous, non-tail-controlled periodic flows into:
- `H1`: two-dimensional / `z`-invariant periodic flows (proved globally regular by Ladyzhenskaya 1959),
- `H2`: genuinely three-dimensional `z`-dependent periodic flows.
-/

namespace OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R1_H2_R1

open NavierStokes Set InnerProductSpace ContDiff EuclideanGeometry
open scoped Laplacian

private lemma isOnePeriodic_int_shift {α : Type*} {w : ℝ³ → α} (hw : IsOnePeriodic w)
    (y : ℝ³) (i : Fin 3) (k : ℤ) :
    w (y + (k : ℝ) • EuclideanSpace.single i (1 : ℝ)) = w y := by
  have hnat : ∀ (m : ℕ) (z : ℝ³),
      w (z + (m : ℝ) • EuclideanSpace.single i (1 : ℝ)) = w z := by
    intro m
    induction m with
    | zero =>
      intro z
      simp
    | succ m ih =>
      intro z
      have hstep : z + ((m + 1 : ℕ) : ℝ) • EuclideanSpace.single i (1 : ℝ) =
          (z + (m : ℝ) • EuclideanSpace.single i (1 : ℝ)) +
            EuclideanSpace.single i (1 : ℝ) := by
        push_cast
        rw [add_smul, one_smul, add_assoc]
      rw [hstep, hw _ i, ih z]
  rcases k with m | m
  · simpa using hnat m y
  · have hcancel : (y + (Int.negSucc m : ℝ) • EuclideanSpace.single i (1 : ℝ)) +
        ((m + 1 : ℕ) : ℝ) • EuclideanSpace.single i (1 : ℝ) = y := by
      rw [add_assoc, ← add_smul]
      simp
    calc
      w (y + (Int.negSucc m : ℝ) • EuclideanSpace.single i (1 : ℝ))
        = w ((y + (Int.negSucc m : ℝ) • EuclideanSpace.single i (1 : ℝ)) +
            ((m + 1 : ℕ) : ℝ) • EuclideanSpace.single i (1 : ℝ)) :=
          (hnat (m + 1) _).symm
      _ = w y := by rw [hcancel]

private lemma isOnePeriodic_eq_unit_cube {α : Type*} {w : ℝ³ → α} (hw : IsOnePeriodic w)
    (x : ℝ³) :
    ∃ y : ℝ³,
      y ∈ (fun f : Fin 3 → ℝ => ∑ i : Fin 3, f i • EuclideanSpace.single i (1 : ℝ)) ''
        Set.pi univ (fun _ : Fin 3 => Icc (0 : ℝ) 1) ∧
      w x = w y := by
  let f : Fin 3 → ℝ := fun i => Int.fract (x i)
  let y : ℝ³ := ∑ i : Fin 3, f i • EuclideanSpace.single i (1 : ℝ)
  have hy_mem : y ∈ (fun g : Fin 3 → ℝ => ∑ i : Fin 3, g i • EuclideanSpace.single i (1 : ℝ)) ''
      Set.pi univ (fun _ : Fin 3 => Icc (0 : ℝ) 1) :=
    ⟨f, fun i _ => ⟨Int.fract_nonneg (x i), (Int.fract_lt_one (x i)).le⟩, rfl⟩
  have hx_eq : x = ((y + (⌊x 0⌋ : ℝ) • EuclideanSpace.single 0 (1 : ℝ)) +
      (⌊x 1⌋ : ℝ) • EuclideanSpace.single 1 (1 : ℝ)) +
      (⌊x 2⌋ : ℝ) • EuclideanSpace.single 2 (1 : ℝ) := by
    ext j
    dsimp only [y, f]
    rw [Fin.sum_univ_three]
    fin_cases j <;> simp [Int.fract_add_floor]
  refine ⟨y, hy_mem, ?_⟩
  rw [hx_eq, isOnePeriodic_int_shift hw _ 2 ⌊x 2⌋,
    isOnePeriodic_int_shift hw _ 1 ⌊x 1⌋, isOnePeriodic_int_shift hw _ 0 ⌊x 0⌋]

private lemma periodic_compact_slab_bound {T t₀ : ℝ} {v : ℝ³ → ℝ → ℝ³}
    (ht₀ : t₀ ∈ Ico 0 T)
    (hv_smooth : ContDiffOn ℝ ∞ (↿v) (univ ×ˢ Ico 0 T))
    (hv_per : ∀ t ∈ Ico 0 T, IsOnePeriodic (v · t)) :
    ∃ M₁ : ℝ, ∀ (x : ℝ³), ∀ t ∈ Icc 0 t₀, ‖v x t‖ ≤ M₁ := by
  let φ : (Fin 3 → ℝ) → ℝ³ := fun f => ∑ i : Fin 3, f i • EuclideanSpace.single i (1 : ℝ)
  let Q : Set ℝ³ := φ '' Set.pi univ (fun _ : Fin 3 => Icc (0 : ℝ) 1)
  have hφ_cont : Continuous φ :=
    continuous_finsetSum Finset.univ fun i _ => (continuous_apply i).smul continuous_const
  have hQ_comp : IsCompact Q := (isCompact_univ_pi fun _ => isCompact_Icc).image hφ_cont
  have hK_comp : IsCompact (Q ×ˢ Icc (0 : ℝ) t₀) := hQ_comp.prod isCompact_Icc
  have hsub : Q ×ˢ Icc (0 : ℝ) t₀ ⊆ univ ×ˢ Ico 0 T := by
    rintro ⟨y, t⟩ ⟨_, ht⟩
    exact ⟨mem_univ y, ⟨ht.1, lt_of_le_of_lt ht.2 ht₀.2⟩⟩
  obtain ⟨M₁, hM₁⟩ := hK_comp.exists_bound_of_continuousOn (hv_smooth.continuousOn.mono hsub)
  refine ⟨M₁, fun x t ht => ?_⟩
  have ht_Ico : t ∈ Ico 0 T := ⟨ht.1, lt_of_le_of_lt ht.2 ht₀.2⟩
  obtain ⟨y, hyQ, hxy⟩ := isOnePeriodic_eq_unit_cube (hv_per t ht_Ico) x
  rw [hxy]
  exact hM₁ (y, t) ⟨hyQ, ht⟩

private lemma tail_controlled_bounded {T t₀ : ℝ} {v : ℝ³ → ℝ → ℝ³}
    (ht₀ : t₀ ∈ Ico 0 T)
    (hv_smooth : ContDiffOn ℝ ∞ (↿v) (univ ×ˢ Ico 0 T))
    (hv_per : ∀ t ∈ Ico 0 T, IsOnePeriodic (v · t))
    (htail : ∀ (x : ℝ³), ∀ t ∈ Ico t₀ T, ‖v x t‖ ≤ ‖v x t₀‖) :
    ∃ M : ℝ, ∀ (x : ℝ³), ∀ t ∈ Ico 0 T, ‖v x t‖ ≤ M := by
  obtain ⟨M₁, hM₁⟩ := periodic_compact_slab_bound ht₀ hv_smooth hv_per
  refine ⟨M₁, fun x t ht => ?_⟩
  by_cases hle : t ≤ t₀
  · exact hM₁ x t ⟨ht.1, hle⟩
  · push Not at hle
    exact (htail x t ⟨hle.le, ht.2⟩).trans (hM₁ x t₀ ⟨ht₀.1, le_rfl⟩)

private lemma exists_gradient_eq_zero_of_isOnePeriodic {g : ℝ³ → ℝ}
    (hg_cont : Continuous g) (hg_per : IsOnePeriodic g) :
    ∃ x_max : ℝ³, gradient g x_max = 0 := by
  let φ : (Fin 3 → ℝ) → ℝ³ := fun f => ∑ i : Fin 3, f i • EuclideanSpace.single i (1 : ℝ)
  let Q : Set ℝ³ := φ '' Set.pi univ (fun _ : Fin 3 => Icc (0 : ℝ) 1)
  have hφ_cont : Continuous φ :=
    continuous_finsetSum Finset.univ fun i _ => (continuous_apply i).smul continuous_const
  have hQ_comp : IsCompact Q := (isCompact_univ_pi fun _ => isCompact_Icc).image hφ_cont
  have hQ_ne : Q.Nonempty := ⟨φ 0, ⟨0, fun _ _ => ⟨le_rfl, zero_le_one⟩, rfl⟩⟩
  obtain ⟨x_max, _, hmaxQ⟩ := hQ_comp.exists_isMaxOn hQ_ne hg_cont.continuousOn
  have hloc : IsLocalMax g x_max := Filter.Eventually.of_forall fun x => by
    obtain ⟨y, hyQ, hxy⟩ := isOnePeriodic_eq_unit_cube hg_per x
    rw [hxy]
    exact hmaxQ hyQ
  have hfd : fderiv ℝ g x_max = 0 := hloc.fderiv_eq_zero
  refine ⟨x_max, ?_⟩
  simp [gradient, hfd]

private lemma spatially_homogeneous_bounded {u₀ : ℝ³ → ℝ³} {T : ℝ} (hT : 0 < T)
    {v : ℝ³ → ℝ → ℝ³} {p : ℝ³ → ℝ → ℝ}
    (hns : ∀ (x : ℝ³), ∀ t ∈ Ico 0 T,
      derivWithin (v x ·) (Ici 0) t + fderiv ℝ (v · t) x (v x t) =
        Δ (v · t) x - gradient (p · t) x)
    (hinit : ∀ (x : ℝ³), v x 0 = u₀ x)
    (hv_smooth : ContDiffOn ℝ ∞ (↿v) (univ ×ˢ Ico 0 T))
    (hp_smooth : ContDiffOn ℝ ∞ (↿p) (univ ×ˢ Ico 0 T))
    (hp_per : ∀ t ∈ Ico 0 T, IsOnePeriodic (p · t))
    (hhom : ∀ t ∈ Ico 0 T, ∀ (x : ℝ³), v x t = v 0 t) :
    ∃ M : ℝ, ∀ (x : ℝ³), ∀ t ∈ Ico 0 T, ‖v x t‖ ≤ M := by
  have hderiv0 : ∀ t ∈ Ico 0 T, HasDerivWithinAt (fun s => v 0 s) (0 : ℝ³) (Ico 0 T) t := by
    intro t ht
    have hp_x : ContDiffOn ℝ ∞ (fun x : ℝ³ => (↿p) (x, t)) univ :=
      hp_smooth.comp (contDiff_id.prodMk contDiff_const).contDiffOn
        (fun x _ => ⟨mem_univ x, ht⟩)
    have hp_cont : Continuous (fun x : ℝ³ => p x t) := (contDiffOn_univ.mp hp_x).continuous
    obtain ⟨x_max, hgrad⟩ := exists_gradient_eq_zero_of_isOnePeriodic hp_cont (hp_per t ht)
    have hv_const : (fun x : ℝ³ => v x t) = fun _ : ℝ³ => v 0 t :=
      funext fun x => hhom t ht x
    have hpde := hns x_max t ht
    rw [hv_const] at hpde
    have hf0 : fderiv ℝ (fun _ : ℝ³ => v 0 t) x_max (v x_max t) = 0 := by simp
    have hlap0 : Δ (fun _ : ℝ³ => v 0 t) x_max = 0 := by simp
    rw [hf0, hlap0, hgrad, add_zero, sub_zero] at hpde
    have hv_t : ContDiffOn ℝ ∞ (fun s : ℝ => (↿v) (x_max, s)) (Ico 0 T) :=
      hv_smooth.comp (contDiff_const.prodMk contDiff_id).contDiffOn
        (fun _ hs => ⟨mem_univ x_max, hs⟩)
    have h_ico : HasDerivWithinAt (fun s => v x_max s)
        (derivWithin (fun s => v x_max s) (Ico 0 T) t) (Ico 0 T) t :=
      (hv_t.differentiableOn (by simp) t ht).hasDerivWithinAt
    have hnhds : nhdsWithin t (Ico 0 T) = nhdsWithin t (Ici 0) := by
      apply le_antisymm (nhdsWithin_mono t Ico_subset_Ici_self)
      rw [nhdsWithin, nhdsWithin, le_inf_iff]
      refine ⟨inf_le_left, Filter.le_principal_iff.mpr ?_⟩
      filter_upwards [Filter.inter_mem_inf (Iio_mem_nhds ht.2)
        (Filter.mem_principal_self (Ici 0))] with s ⟨hsT, hs0⟩
      exact ⟨hs0, hsT⟩
    have h_ici : HasDerivWithinAt (fun s => v x_max s)
        (derivWithin (fun s => v x_max s) (Ico 0 T) t) (Ici 0) t := by
      rw [hasDerivWithinAt_iff_isLittleO, ← hnhds, ← hasDerivWithinAt_iff_isLittleO]
      exact h_ico
    have h_eq0 : derivWithin (fun s => v x_max s) (Ico 0 T) t = 0 := by
      rw [← h_ici.derivWithin (uniqueDiffOn_Ici 0 t ht.1)]
      exact hpde
    rw [h_eq0] at h_ico
    rw [hasDerivWithinAt_iff_isLittleO] at h_ico ⊢
    refine h_ico.congr' ?_ Filter.EventuallyEq.rfl
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [hhom s hs x_max, hhom t ht x_max]
  refine ⟨‖u₀ 0‖, fun x t ht => ?_⟩
  have hdiff0 : ‖v 0 t - v 0 0‖ ≤ (0 : ℝ) * ‖t - 0‖ :=
    (convex_Ico 0 T).norm_image_sub_le_of_norm_hasDerivWithin_le hderiv0
      (fun _ _ => by simp) ⟨le_rfl, hT⟩ ht
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hdiff0
  rw [hhom t ht x, hdiff0, hinit 0]

/-- Two-dimensional / `z`-invariant unforced periodic Navier-Stokes solutions on `[0, T)`
(global regularity proved by Ladyzhenskaya 1959), after excluding tail-controlled and spatially
homogeneous flows. -/
def H1 : Prop :=
  ∀ u₀ : ℝ³ → ℝ³, InitialVelocityConditionPeriodic u₀ →
    ∀ T > (0 : ℝ), ∀ (v : ℝ³ → ℝ → ℝ³) (p : ℝ³ → ℝ → ℝ),
      ((∀ x : ℝ³, ∀ t ∈ Ico 0 T,
          derivWithin (v x ·) (Ici 0) t + fderiv ℝ (v · t) x (v x t) =
            Δ (v · t) x - gradient (p · t) x) ∧
        (∀ x : ℝ³, ∀ t ∈ Ico 0 T, ∇⬝ (v · t) x = 0) ∧ (∀ x : ℝ³, v x 0 = u₀ x) ∧
        ContDiffOn ℝ ∞ (↿v) (univ ×ˢ Ico 0 T) ∧ ContDiffOn ℝ ∞ (↿p) (univ ×ˢ Ico 0 T) ∧
        (∀ t ∈ Ico 0 T, IsOnePeriodic (v · t)) ∧ (∀ t ∈ Ico 0 T, IsOnePeriodic (p · t))) →
      (¬ ∃ t₀ : ℝ, t₀ ∈ Ico 0 T ∧ ∀ x : ℝ³, ∀ t ∈ Ico t₀ T, ‖v x t‖ ≤ ‖v x t₀‖) →
      (¬ ∀ t ∈ Ico 0 T, ∀ x : ℝ³, v x t = v 0 t) →
      (∀ t ∈ Ico 0 T, ∀ x : ℝ³, ∀ s : ℝ,
        v (x + s • EuclideanSpace.single (2 : Fin 3) 1) t = v x t) →
      ∃ M : ℝ, ∀ x : ℝ³, ∀ t ∈ Ico 0 T, ‖v x t‖ ≤ M

/-- Genuinely three-dimensional `z`-dependent unforced periodic Navier-Stokes open core on `[0, T)`,
after excluding tail-controlled and spatially homogeneous flows. -/
def H2 : Prop :=
  ∀ u₀ : ℝ³ → ℝ³, InitialVelocityConditionPeriodic u₀ →
    ∀ T > (0 : ℝ), ∀ (v : ℝ³ → ℝ → ℝ³) (p : ℝ³ → ℝ → ℝ),
      ((∀ x : ℝ³, ∀ t ∈ Ico 0 T,
          derivWithin (v x ·) (Ici 0) t + fderiv ℝ (v · t) x (v x t) =
            Δ (v · t) x - gradient (p · t) x) ∧
        (∀ x : ℝ³, ∀ t ∈ Ico 0 T, ∇⬝ (v · t) x = 0) ∧ (∀ x : ℝ³, v x 0 = u₀ x) ∧
        ContDiffOn ℝ ∞ (↿v) (univ ×ˢ Ico 0 T) ∧ ContDiffOn ℝ ∞ (↿p) (univ ×ˢ Ico 0 T) ∧
        (∀ t ∈ Ico 0 T, IsOnePeriodic (v · t)) ∧ (∀ t ∈ Ico 0 T, IsOnePeriodic (p · t))) →
      (¬ ∃ t₀ : ℝ, t₀ ∈ Ico 0 T ∧ ∀ x : ℝ³, ∀ t ∈ Ico t₀ T, ‖v x t‖ ≤ ‖v x t₀‖) →
      (¬ ∀ t ∈ Ico 0 T, ∀ x : ℝ³, v x t = v 0 t) →
      (¬ ∀ t ∈ Ico 0 T, ∀ x : ℝ³, ∀ s : ℝ,
        v (x + s • EuclideanSpace.single (2 : Fin 3) 1) t = v x t) →
      ∃ M : ℝ, ∀ x : ℝ³, ∀ t ∈ Ico 0 T, ‖v x t‖ ≤ M

theorem main : H1 → H2 →
    OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R1.H2 := by
  intro h1 h2 u₀ hu₀ T hT v p hsol
  by_cases htail : ∃ t₀ : ℝ, t₀ ∈ Ico 0 T ∧ ∀ x : ℝ³, ∀ t ∈ Ico t₀ T, ‖v x t‖ ≤ ‖v x t₀‖
  · obtain ⟨t₀, ht₀, hbound⟩ := htail
    exact tail_controlled_bounded ht₀ hsol.2.2.2.1 hsol.2.2.2.2.2.1 hbound
  by_cases hhom : ∀ t ∈ Ico 0 T, ∀ x : ℝ³, v x t = v 0 t
  · exact spatially_homogeneous_bounded hT hsol.1 hsol.2.2.1 hsol.2.2.2.1 hsol.2.2.2.2.1
      hsol.2.2.2.2.2.2 hhom
  by_cases hz : ∀ t ∈ Ico 0 T, ∀ x : ℝ³, ∀ s : ℝ,
      v (x + s • EuclideanSpace.single (2 : Fin 3) 1) t = v x t
  · exact h1 u₀ hu₀ T hT v p hsol htail hhom hz
  · exact h2 u₀ hu₀ T hT v p hsol htail hhom hz

end OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R1_H2_R1
