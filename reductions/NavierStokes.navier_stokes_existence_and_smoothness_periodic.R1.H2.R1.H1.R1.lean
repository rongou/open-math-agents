import OMAReductions.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R1_H2_R1
import Mathlib.Tactic

/-!
# Two-and-a-half-dimensional periodic flows: a maximum principle for the vertical velocity

This file reduces `OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R1_H2_R1.H1`
(an a priori sup bound on `[0, T)` for smooth `1`-periodic Navier–Stokes solutions at viscosity
`1` whose velocity is invariant under every vertical translation `x ↦ x + s • e₃`) to three
classical, independent statements about the horizontal part of the flow.

What `main` proves unconditionally, for such a `z`-invariant solution `(v, p)`:

1. **The vertical pressure gradient vanishes** (`pressure_vertical`). Every term of the momentum
   equation except `∇p` is invariant under vertical translations (translation invariance of
   `fderiv`, of the Laplacian through `iteratedFDeriv`, and of the time derivative, which only
   sees `[0, T)`), hence so is `∇p`. Thus `s ↦ p (x + s • e₃) t` has constant derivative
   `∂₃ p (x, t)`, and `1`-periodicity of the pressure forces this constant to be `0`.
2. **The vertical velocity solves a transport–diffusion equation** (`functional_eq`): for every
   continuous linear functional `L` killing `∇p`, `f = L ∘ v` satisfies
   `∂ₜ f + ∇f · v = Δ f` on `ℝ³ × [0, T)`.
3. **Maximum principle** (`max_principle`). A smooth, spatially `1`-periodic solution of
   `∂ₜ f + ∇f · b = Δ f` on `[0, T)` never exceeds `sup f(·, 0)`. The proof perturbs to
   `f - ε t`, takes a maximum over the compact set `[0, 1]³ × [0, t₁]`, uses periodicity to make
   it a global spatial maximum, and combines the first and second derivative tests in space
   (`fderiv = 0`, `Δ ≤ 0`, the latter from a one-dimensional mean value argument along each
   coordinate direction) with the one-sided time derivative test.

Applied to `L = ±⟪e₃, ·⟫` this gives `|v₃| ≤ sup |u₀,₃|` on `ℝ³ × [0, T)`.

The horizontal components are handled by the hypotheses:
* `H1`: the two-dimensional vorticity bound. For a `z`-invariant solution the vertical vorticity
  `ω = ∂₁v₂ - ∂₂v₁` solves the same transport–diffusion equation (two-dimensional vorticity
  equation), so it is bounded on `ℝ³ × [0, T)` by the maximum principle.
* `H2`: the static two-dimensional Biot–Savart estimate on the torus: a smooth, `1`-periodic,
  `z`-invariant, divergence-free field satisfies `w₁² + w₂² ≤ C (‖w‖²_{L²([0,1]³)} + ‖ω‖²_∞)`
  (the mean is controlled by the `L²` norm, and the mean-free part is `∇^⊥ Δ⁻¹ ω`, whose
  kernel gradient is integrable in two dimensions).
* `H3`: Leray's `L²` energy bound on `[0, T)` for smooth periodic solutions.

The two remaining hypotheses of the target (not eventually pointwise decreasing, not spatially
homogeneous) are not needed.

Coordinates are numbered `0, 1, 2` in Lean: `e₃` is `EuclideanSpace.single 2 1`, `v₃` is `v x t 2`,
and `ω` is `∂₀ v₁ - ∂₁ v₀` in the statements below.
-/

namespace OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R1_H2_R1_H1_R1

open NavierStokes Set InnerProductSpace ContDiff EuclideanGeometry Filter Topology
open scoped Laplacian

def H1 : Prop :=
  ∀ u₀ : ℝ³ → ℝ³, InitialVelocityConditionPeriodic u₀ →
    ∀ T > (0 : ℝ), ∀ (v : ℝ³ → ℝ → ℝ³) (p : ℝ³ → ℝ → ℝ),
      ((∀ x : ℝ³, ∀ t ∈ Ico 0 T,
          derivWithin (v x ·) (Ici 0) t + fderiv ℝ (v · t) x (v x t) =
            Δ (v · t) x - gradient (p · t) x) ∧
        (∀ x : ℝ³, ∀ t ∈ Ico 0 T, ∇⬝ (v · t) x = 0) ∧ (∀ x : ℝ³, v x 0 = u₀ x) ∧
        ContDiffOn ℝ ∞ (↿v) (univ ×ˢ Ico 0 T) ∧ ContDiffOn ℝ ∞ (↿p) (univ ×ˢ Ico 0 T) ∧
        (∀ t ∈ Ico 0 T, IsOnePeriodic (v · t)) ∧ (∀ t ∈ Ico 0 T, IsOnePeriodic (p · t))) →
      (∀ t ∈ Ico 0 T, ∀ x : ℝ³, ∀ s : ℝ,
        v (x + s • EuclideanSpace.single (2 : Fin 3) 1) t = v x t) →
      ∃ Ω : ℝ, ∀ x : ℝ³, ∀ t ∈ Ico 0 T,
        |(fderiv ℝ (v · t) x (EuclideanSpace.single 0 1)) 1 -
          (fderiv ℝ (v · t) x (EuclideanSpace.single 1 1)) 0| ≤ Ω

def H2 : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ w : ℝ³ → ℝ³, ContDiff ℝ ∞ w → IsOnePeriodic w →
    (∀ x : ℝ³, ∀ s : ℝ, w (x + s • EuclideanSpace.single (2 : Fin 3) 1) = w x) →
    (∀ x : ℝ³, ∇⬝ w x = 0) →
    ∀ Ω : ℝ, (∀ x : ℝ³, |(fderiv ℝ w x (EuclideanSpace.single 0 1)) 1 -
        (fderiv ℝ w x (EuclideanSpace.single 1 1)) 0| ≤ Ω) →
      ∀ y : ℝ³, (w y 0) ^ 2 + (w y 1) ^ 2 ≤
        C * ((∫ x in ({z : ℝ³ | ∀ i : Fin 3, z i ∈ Icc (0 : ℝ) 1} : Set ℝ³), ‖w x‖ ^ 2) +
          Ω ^ 2)

def H3 : Prop :=
  ∀ u₀ : ℝ³ → ℝ³, InitialVelocityConditionPeriodic u₀ →
    ∀ T > (0 : ℝ), ∀ (v : ℝ³ → ℝ → ℝ³) (p : ℝ³ → ℝ → ℝ),
      ((∀ x : ℝ³, ∀ t ∈ Ico 0 T,
          derivWithin (v x ·) (Ici 0) t + fderiv ℝ (v · t) x (v x t) =
            Δ (v · t) x - gradient (p · t) x) ∧
        (∀ x : ℝ³, ∀ t ∈ Ico 0 T, ∇⬝ (v · t) x = 0) ∧ (∀ x : ℝ³, v x 0 = u₀ x) ∧
        ContDiffOn ℝ ∞ (↿v) (univ ×ˢ Ico 0 T) ∧ ContDiffOn ℝ ∞ (↿p) (univ ×ˢ Ico 0 T) ∧
        (∀ t ∈ Ico 0 T, IsOnePeriodic (v · t)) ∧ (∀ t ∈ Ico 0 T, IsOnePeriodic (p · t))) →
      ∃ E₀ : ℝ, 0 ≤ E₀ ∧ ∀ t ∈ Ico 0 T,
        (∫ x in ({z : ℝ³ | ∀ i : Fin 3, z i ∈ Icc (0 : ℝ) 1} : Set ℝ³), ‖v x t‖ ^ 2) ≤ E₀

lemma per_int_shift {α : Type*} {w : ℝ³ → α} (hw : IsOnePeriodic w) (i : Fin 3) :
    ∀ (k : ℤ) (y : ℝ³), w (y + (k : ℝ) • EuclideanSpace.single i (1 : ℝ)) = w y := by
  have hnat : ∀ (m : ℕ) (z : ℝ³), w (z + (m : ℝ) • EuclideanSpace.single i (1 : ℝ)) = w z := by
    intro m
    induction m with
    | zero => intro z; simp
    | succ m ih =>
      intro z
      rw [Nat.cast_succ, add_smul, one_smul, ← add_assoc, hw _ i, ih z]
  intro k y
  rcases Int.eq_nat_or_neg k with ⟨m, rfl | rfl⟩
  · simpa using hnat m y
  · have h := hnat m (y + ((-(m : ℤ) : ℤ) : ℝ) • EuclideanSpace.single i (1 : ℝ))
    rw [add_assoc, ← add_smul] at h
    simp only [Int.cast_neg, Int.cast_natCast, neg_add_cancel, zero_smul, add_zero] at h
    rw [Int.cast_neg, Int.cast_natCast]
    exact h.symm

lemma per_rep {α : Type*} {w : ℝ³ → α} (hw : IsOnePeriodic w) (x : ℝ³) :
    w x = w (∑ i : Fin 3, Int.fract (x i) • EuclideanSpace.single i (1 : ℝ)) := by
  have hx : x = (((∑ i : Fin 3, Int.fract (x i) • EuclideanSpace.single i (1 : ℝ)) +
      ((⌊x 0⌋ : ℤ) : ℝ) • EuclideanSpace.single 0 (1 : ℝ)) +
      ((⌊x 1⌋ : ℤ) : ℝ) • EuclideanSpace.single 1 (1 : ℝ)) +
      ((⌊x 2⌋ : ℤ) : ℝ) • EuclideanSpace.single 2 (1 : ℝ) := by
    ext j
    rw [Fin.sum_univ_three]
    fin_cases j <;> simp [Int.fract_add_floor]
  conv_lhs => rw [hx]
  rw [per_int_shift hw 2, per_int_shift hw 1, per_int_shift hw 0]

lemma cube_compact :
    IsCompact ((fun c : Fin 3 → ℝ => ∑ i : Fin 3, c i • EuclideanSpace.single i (1 : ℝ)) ''
      Set.pi univ (fun _ : Fin 3 => Icc (0 : ℝ) 1)) := by
  refine (isCompact_univ_pi fun _ => isCompact_Icc).image ?_
  fun_prop

lemma rep_mem (x : ℝ³) :
    (∑ i : Fin 3, Int.fract (x i) • EuclideanSpace.single i (1 : ℝ)) ∈
      ((fun c : Fin 3 → ℝ => ∑ i : Fin 3, c i • EuclideanSpace.single i (1 : ℝ)) ''
        Set.pi univ (fun _ : Fin 3 => Icc (0 : ℝ) 1)) :=
  ⟨fun i => Int.fract (x i), fun _ _ => ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, rfl⟩

/-- Second-derivative test along a line: at a global maximum the second directional derivative
is nonpositive. -/
lemma second_deriv_nonpos {F : ℝ³ → ℝ} {x₀ : ℝ³} (hF : ContDiff ℝ 2 F)
    (hmax : ∀ y, F y ≤ F x₀) (u : ℝ³) : iteratedFDeriv ℝ 2 F x₀ ![u, u] ≤ 0 := by
  rw [iteratedFDeriv_two_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  by_contra hpos'
  have hpos := not_le.mp hpos'
  set c := fderiv ℝ (fderiv ℝ F) x₀ u u with hc
  have hF1 : Differentiable ℝ F := hF.differentiable (by simp)
  have hdF : Differentiable ℝ (fderiv ℝ F) :=
    (hF.fderiv_right (m := 1) (by norm_num)).differentiable (by simp)
  have hline : ∀ s : ℝ, HasDerivAt (fun s : ℝ => x₀ + s • u) u s := fun s => by
    simpa using ((hasDerivAt_id s).smul_const u).const_add x₀
  have hφ : ∀ s : ℝ, HasDerivAt (fun s : ℝ => F (x₀ + s • u)) (fderiv ℝ F (x₀ + s • u) u) s :=
    fun s => (hF1 _).hasFDerivAt.comp_hasDerivAt s (hline s)
  have hψ : HasDerivAt (fun s : ℝ => fderiv ℝ F (x₀ + s • u) u) c 0 := by
    have h1 : HasDerivAt (fun s : ℝ => fderiv ℝ F (x₀ + s • u)) (fderiv ℝ (fderiv ℝ F) x₀ u) 0 := by
      have h0 : HasFDerivAt (fderiv ℝ F) (fderiv ℝ (fderiv ℝ F) x₀) (x₀ + (0 : ℝ) • u) := by
        rw [zero_smul, add_zero]; exact (hdF x₀).hasFDerivAt
      exact h0.comp_hasDerivAt (0 : ℝ) (hline 0)
    have := h1.clm_apply (hasDerivAt_const (0 : ℝ) u)
    simpa using this
  have hψ0 : fderiv ℝ F x₀ u = 0 := by
    have : fderiv ℝ F x₀ = 0 := IsLocalMax.fderiv_eq_zero (Filter.Eventually.of_forall hmax)
    simp [this]
  have hslope := (hasDerivWithinAt_iff_tendsto_slope' (s := Ioi (0 : ℝ)) (by simp)).1
    hψ.hasDerivWithinAt
  have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ),
      0 < slope (fun s : ℝ => fderiv ℝ F (x₀ + s • u) u) 0 s :=
    hslope.eventually (lt_mem_nhds hpos)
  obtain ⟨δ, hδpos, hδ⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hev
  have hδpos' : (0 : ℝ) < δ := hδpos
  have hψpos : ∀ s ∈ Ioo (0 : ℝ) δ, 0 < fderiv ℝ F (x₀ + s • u) u := by
    intro s hs
    have h : 0 < slope (fun s : ℝ => fderiv ℝ F (x₀ + s • u) u) 0 s := hδ hs
    simp only [slope_def_field, zero_smul, add_zero, hψ0, sub_zero] at h
    exact (div_pos_iff_of_pos_right hs.1).1 h
  obtain ⟨ξ, hξ, hξeq⟩ := exists_hasDerivAt_eq_slope (fun s : ℝ => F (x₀ + s • u))
    (fun s : ℝ => fderiv ℝ F (x₀ + s • u) u) (half_pos hδpos')
    (fun s _ => (hφ s).continuousAt.continuousWithinAt) (fun s _ => hφ s)
  have hpos' : 0 < (F (x₀ + (δ / 2) • u) - F (x₀ + (0 : ℝ) • u)) / (δ / 2 - 0) := by
    rw [← hξeq]
    exact hψpos ξ ⟨hξ.1, by linarith [hξ.2]⟩
  have hle := hmax (x₀ + (δ / 2) • u)
  simp only [zero_smul, add_zero, sub_zero] at hpos'
  have : 0 < F (x₀ + (δ / 2) • u) - F x₀ := (div_pos_iff_of_pos_right (by linarith)).1 hpos'
  linarith

lemma laplacian_nonpos_of_max {F : ℝ³ → ℝ} {x₀ : ℝ³} (hF : ContDiff ℝ 2 F)
    (hmax : ∀ y, F y ≤ F x₀) : Δ F x₀ ≤ 0 := by
  rw [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  exact Finset.sum_nonpos fun _ _ => second_deriv_nonpos hF hmax _

/-- Maximum principle for a smooth, spatially `1`-periodic solution of a transport–diffusion
equation `∂ₜ f + (∇ f) · b = Δ f` on `[0, T)`. -/
lemma max_principle {T M₀ : ℝ} {f : ℝ³ → ℝ → ℝ} {b : ℝ³ → ℝ → ℝ³}
    (hcont : ContinuousOn (fun z : ℝ³ × ℝ => f z.1 z.2) (univ ×ˢ Ico 0 T))
    (hx : ∀ t ∈ Ico 0 T, ContDiff ℝ 2 (f · t))
    (ht : ∀ x, ∀ t ∈ Ico 0 T, DifferentiableWithinAt ℝ (f x ·) (Ici 0) t)
    (hper : ∀ t ∈ Ico 0 T, IsOnePeriodic (f · t))
    (heq : ∀ x, ∀ t ∈ Ico 0 T,
      derivWithin (f x ·) (Ici 0) t + fderiv ℝ (f · t) x (b x t) = Δ (f · t) x)
    (h0 : ∀ x, f x 0 ≤ M₀) :
    ∀ x, ∀ t ∈ Ico 0 T, f x t ≤ M₀ := by
  intro x₁ t₁ ht₁
  by_contra hlt'
  have hlt := not_le.mp hlt'
  have ht₁pos : 0 < t₁ := by
    rcases ht₁.1.lt_or_eq with h | h
    · exact h
    · exfalso; rw [← h] at hlt; linarith [h0 x₁]
  set ε : ℝ := (f x₁ t₁ - M₀) / (2 * t₁) with hε
  have hεpos : 0 < ε := div_pos (by linarith) (by linarith)
  have hεt : ε * t₁ = (f x₁ t₁ - M₀) / 2 := by rw [hε]; field_simp
  set Q : Set ℝ³ := (fun c : Fin 3 → ℝ => ∑ i : Fin 3, c i • EuclideanSpace.single i (1 : ℝ)) ''
      Set.pi univ (fun _ : Fin 3 => Icc (0 : ℝ) 1) with hQdef
  have hrep : ∀ y : ℝ³, ∃ y' ∈ Q, ∀ t ∈ Ico 0 T, f y t = f y' t := fun y =>
    ⟨_, rep_mem y, fun t ht => per_rep (hper t ht) y⟩
  set K : Set (ℝ³ × ℝ) := Q ×ˢ Icc 0 t₁ with hKdef
  have hK : IsCompact K := cube_compact.prod isCompact_Icc
  have hKsub : K ⊆ univ ×ˢ Ico 0 T := fun z hz =>
    ⟨mem_univ _, hz.2.1, lt_of_le_of_lt hz.2.2 ht₁.2⟩
  set g : ℝ³ × ℝ → ℝ := fun z => f z.1 z.2 - ε * z.2 with hgdef
  have hg : ContinuousOn g K :=
    (hcont.mono hKsub).sub (continuousOn_const.mul continuous_snd.continuousOn)
  obtain ⟨y₁, hy₁Q, hy₁⟩ := hrep x₁
  have hy₁K : (y₁, t₁) ∈ K := ⟨hy₁Q, ht₁.1, le_rfl⟩
  obtain ⟨⟨xs, ts⟩, hzs, hmax⟩ := hK.exists_isMaxOn ⟨_, hy₁K⟩ hg
  have hts : ts ∈ Icc 0 t₁ := hzs.2
  have htsT : ts ∈ Ico 0 T := ⟨hts.1, lt_of_le_of_lt hts.2 ht₁.2⟩
  have hbig : M₀ < f xs ts - ε * ts := by
    have h : g (y₁, t₁) ≤ g (xs, ts) := hmax hy₁K
    simp only [hgdef] at h
    rw [← hy₁ t₁ ht₁] at h
    linarith
  have htspos : 0 < ts := by
    rcases hts.1.lt_or_eq with h | h
    · exact h
    · exfalso; rw [← h] at hbig; linarith [h0 xs]
  have hspace : ∀ y, f y ts ≤ f xs ts := by
    intro y
    obtain ⟨y', hy'Q, hy'⟩ := hrep y
    have h : g (y', ts) ≤ g (xs, ts) := hmax (show (y', ts) ∈ K from ⟨hy'Q, hts⟩)
    simp only [hgdef] at h
    rw [hy' ts htsT]
    linarith
  have hD : fderiv ℝ (f · ts) xs = 0 :=
    IsLocalMax.fderiv_eq_zero (Filter.Eventually.of_forall hspace)
  have hΔ : Δ (f · ts) xs ≤ 0 := laplacian_nonpos_of_max (hx ts htsT) hspace
  have hnhds : Ici (0 : ℝ) ∈ 𝓝 ts := Ici_mem_nhds htspos
  have hda : DifferentiableAt ℝ (f xs ·) ts := (ht xs ts htsT).differentiableAt hnhds
  have hdw : derivWithin (f xs ·) (Ici 0) ts = deriv (f xs ·) ts := derivWithin_of_mem_nhds hnhds
  have hH : HasDerivAt (fun τ => f xs τ - ε * τ) (deriv (f xs ·) ts - ε) ts := by
    have h := hda.hasDerivAt.sub ((hasDerivAt_id' ts).const_mul ε)
    rw [mul_one] at h
    exact h
  have hslope := (hasDerivWithinAt_iff_tendsto_slope' (s := Iio ts) (by simp)).1
    hH.hasDerivWithinAt
  have hev : ∀ᶠ τ in 𝓝[<] ts, 0 ≤ slope (fun τ => f xs τ - ε * τ) ts τ := by
    filter_upwards [Ioo_mem_nhdsLT htspos] with τ hτ
    have hτK : (xs, τ) ∈ K := ⟨hzs.1, hτ.1.le, hτ.2.le.trans hts.2⟩
    have h : g (xs, τ) ≤ g (xs, ts) := hmax hτK
    simp only [hgdef] at h
    rw [slope_def_field]
    exact div_nonneg_of_nonpos (by linarith) (by linarith [hτ.2])
  have htime : 0 ≤ deriv (f xs ·) ts - ε := ge_of_tendsto hslope hev
  have hE := heq xs ts htsT
  rw [hD, hdw] at hE
  simp only [zero_apply, add_zero] at hE
  linarith


lemma slice_x {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {w : ℝ³ → ℝ → F} {T : ℝ}
    (hw : ContDiffOn ℝ ∞ (↿w) (univ ×ˢ Ico 0 T)) {t : ℝ} (ht : t ∈ Ico 0 T) :
    ContDiff ℝ ∞ (w · t) := by
  have : ContDiffOn ℝ ∞ (fun x : ℝ³ => (↿w) (x, t)) univ :=
    hw.comp (contDiff_id.prodMk contDiff_const).contDiffOn (fun x _ => ⟨mem_univ _, ht⟩)
  exact contDiffOn_univ.mp this

lemma slice_t {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {w : ℝ³ → ℝ → F} {T : ℝ}
    (hw : ContDiffOn ℝ ∞ (↿w) (univ ×ˢ Ico 0 T)) (x : ℝ³) {t : ℝ} (ht : t ∈ Ico 0 T) :
    DifferentiableWithinAt ℝ (w x ·) (Ici 0) t := by
  have h1 : ContDiffOn ℝ ∞ (fun τ : ℝ => (↿w) (x, τ)) (Ico 0 T) :=
    hw.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ hτ => ⟨mem_univ _, hτ⟩)
  have h2 : DifferentiableWithinAt ℝ (w x ·) (Ico 0 T) t :=
    (h1.differentiableOn (by simp)) t ht
  refine h2.mono_of_mem_nhdsWithin ?_
  rw [← Ici_inter_Iio]
  exact inter_mem_nhdsWithin (Ici 0) (Iio_mem_nhds ht.2)

/-- For a `z`-invariant smooth periodic solution, the vertical pressure derivative vanishes. -/
lemma pressure_vertical {T : ℝ} {v : ℝ³ → ℝ → ℝ³} {p : ℝ³ → ℝ → ℝ}
    (hns : ∀ x, ∀ t ∈ Ico 0 T, derivWithin (v x ·) (Ici 0) t + fderiv ℝ (v · t) x (v x t) =
      Δ (v · t) x - gradient (p · t) x)
    (hp : ContDiffOn ℝ ∞ (↿p) (univ ×ˢ Ico 0 T))
    (hpper : ∀ t ∈ Ico 0 T, IsOnePeriodic (p · t))
    (hinv : ∀ t ∈ Ico 0 T, ∀ x : ℝ³, ∀ s : ℝ,
      v (x + s • EuclideanSpace.single (2 : Fin 3) 1) t = v x t) :
    ∀ x, ∀ t ∈ Ico 0 T, fderiv ℝ (p · t) x (EuclideanSpace.single (2 : Fin 3) 1) = 0 := by
  intro x t ht
  set e : ℝ³ := EuclideanSpace.single (2 : Fin 3) (1 : ℝ) with he
  have hgrad : ∀ y, gradient (p · t) y =
      Δ (v · t) y - (derivWithin (v y ·) (Ici 0) t + fderiv ℝ (v · t) y (v y t)) := by
    intro y
    rw [hns y t ht]
    abel
  have hshift : ∀ s : ℝ, gradient (p · t) (x + s • e) = gradient (p · t) x := by
    intro s
    have hfun : (fun y => v (y + s • e) t) = (fun y => v y t) :=
      funext fun y => hinv t ht y s
    have hD : fderiv ℝ (v · t) (x + s • e) = fderiv ℝ (v · t) x := by
      rw [← fderiv_comp_add_right (f := fun y => v y t) (x := x) (s • e)]
      exact congrArg (fun g => fderiv ℝ g x) hfun
    have hL : Δ (v · t) (x + s • e) = Δ (v · t) x := by
      rw [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
      simp only
      rw [← iteratedFDeriv_comp_add_right (f := fun y => v y t) 2 (s • e) x]
      rw [hfun]
    have hT : derivWithin (v (x + s • e) ·) (Ici 0) t = derivWithin (v x ·) (Ici 0) t := by
      apply Filter.EventuallyEq.derivWithin_eq
      · filter_upwards [inter_mem_nhdsWithin (Ici 0) (Iio_mem_nhds ht.2)] with τ hτ
        exact hinv τ ⟨hτ.1, hτ.2⟩ x s
      · exact hinv t ht x s
    rw [hgrad, hgrad, hD, hL, hT, hinv t ht x s]
  have hps : ContDiff ℝ ∞ (p · t) := slice_x hp ht
  have hline : ∀ s : ℝ, HasDerivAt (fun s : ℝ => x + s • e) e s := fun s => by
    simpa using ((hasDerivAt_id s).smul_const e).const_add x
  set c := fderiv ℝ (p · t) x e with hc
  have hderiv : ∀ s : ℝ, HasDerivAt (fun s : ℝ => p (x + s • e) t) c s := by
    intro s
    have h1 := ((hps.differentiable (by simp)) (x + s • e)).hasFDerivAt.comp_hasDerivAt s
      (hline s)
    have hfd : fderiv ℝ (p · t) (x + s • e) = fderiv ℝ (p · t) x := by
      have := hshift s
      simp only [gradient] at this
      exact (toDual ℝ ℝ³).symm.injective this
    rw [hfd] at h1
    exact h1
  have hdiff : ∀ s : ℝ, HasDerivAt (fun s : ℝ => p (x + s • e) t - c * s) 0 s := by
    intro s
    have h := (hderiv s).sub ((hasDerivAt_id' s).const_mul c)
    rw [mul_one, sub_self] at h
    exact h
  have hconst := is_const_of_deriv_eq_zero (fun s => (hdiff s).differentiableAt)
    (fun s => (hdiff s).deriv) 1 0
  simp only [one_smul, mul_one, zero_smul, add_zero, mul_zero, sub_zero] at hconst
  have hper1 : p (x + e) t = p x t := hpper t ht x 2
  linarith

/-- Any continuous linear functional of the velocity that annihilates the pressure gradient
solves the transport–diffusion equation. -/
lemma functional_eq {T : ℝ} {v : ℝ³ → ℝ → ℝ³} {p : ℝ³ → ℝ → ℝ} (L : ℝ³ →L[ℝ] ℝ)
    (hns : ∀ x, ∀ t ∈ Ico 0 T, derivWithin (v x ·) (Ici 0) t + fderiv ℝ (v · t) x (v x t) =
      Δ (v · t) x - gradient (p · t) x)
    (hv : ContDiffOn ℝ ∞ (↿v) (univ ×ˢ Ico 0 T))
    (hL : ∀ x, ∀ t ∈ Ico 0 T, L (gradient (p · t) x) = 0) :
    ∀ x, ∀ t ∈ Ico 0 T, derivWithin (fun τ => L (v x τ)) (Ici 0) t +
      fderiv ℝ (fun y => L (v y t)) x (v x t) = Δ (fun y => L (v y t)) x := by
  intro x t ht
  have hxs : ContDiff ℝ ∞ (v · t) := slice_x hv ht
  have h1 : derivWithin (fun τ => L (v x τ)) (Ici 0) t = L (derivWithin (v x ·) (Ici 0) t) :=
    (L.hasFDerivAt.comp_hasDerivWithinAt t (slice_t hv x ht).hasDerivWithinAt).derivWithin
      (uniqueDiffOn_Ici 0 t ht.1)
  have h2 : fderiv ℝ (fun y => L (v y t)) x = L.comp (fderiv ℝ (v · t) x) :=
    (L.hasFDerivAt.comp x ((hxs.differentiable (by simp)) x).hasFDerivAt).fderiv
  have h3 : Δ (fun y => L (v y t)) x = L (Δ (v · t) x) := by
    have h := (contDiff_infty.1 hxs 2).contDiffAt.laplacian_CLM_comp_left (l := L) (x := x)
    simpa [Function.comp_def] using h
  rw [h1, h2, h3, ContinuousLinearMap.comp_apply, ← map_add, hns x t ht, map_sub, hL x t ht,
    sub_zero]

lemma per_bdd {F : ℝ³ → ℝ} (hF : Continuous F) (hper : IsOnePeriodic F) :
    ∃ M, ∀ x, F x ≤ M := by
  obtain ⟨M, hM⟩ := cube_compact.exists_bound_of_continuousOn hF.continuousOn
  refine ⟨M, fun x => ?_⟩
  rw [per_rep hper x]
  exact (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hM _ (rep_mem x))

/-- One-sided bound for `L ∘ v` when `L` annihilates the pressure gradient. -/
lemma functional_bound {T : ℝ} (hT : 0 < T) {v : ℝ³ → ℝ → ℝ³} {p : ℝ³ → ℝ → ℝ}
    (L : ℝ³ →L[ℝ] ℝ)
    (hns : ∀ x, ∀ t ∈ Ico 0 T, derivWithin (v x ·) (Ici 0) t + fderiv ℝ (v · t) x (v x t) =
      Δ (v · t) x - gradient (p · t) x)
    (hv : ContDiffOn ℝ ∞ (↿v) (univ ×ˢ Ico 0 T))
    (hvper : ∀ t ∈ Ico 0 T, IsOnePeriodic (v · t))
    (hL : ∀ x, ∀ t ∈ Ico 0 T, L (gradient (p · t) x) = 0) :
    ∃ M, ∀ x, ∀ t ∈ Ico 0 T, L (v x t) ≤ M := by
  have h0T : (0 : ℝ) ∈ Ico 0 T := ⟨le_rfl, hT⟩
  obtain ⟨M, hM⟩ := per_bdd (F := fun x => L (v x 0))
    (L.continuous.comp (slice_x hv h0T).continuous)
    (fun x i => congrArg L (hvper 0 h0T x i))
  refine ⟨M, max_principle (f := fun x t => L (v x t)) (b := v) ?_ ?_ ?_ ?_
    (functional_eq L hns hv hL) hM⟩
  · exact L.continuous.comp_continuousOn hv.continuousOn
  · intro t ht
    exact contDiff_infty.1 (L.contDiff.comp (slice_x hv ht)) 2
  · intro x t ht
    exact L.differentiableAt.comp_differentiableWithinAt t (slice_t hv x ht)
  · intro t ht x i
    exact congrArg L (hvper t ht x i)

lemma grad_inner {f : ℝ³ → ℝ} {x d : ℝ³} : ⟪d, gradient f x⟫_ℝ = fderiv ℝ f x d := by
  rw [real_inner_comm]
  exact toDual_symm_apply

/-- The vertical velocity of a `z`-invariant smooth periodic solution is bounded. -/
lemma vertical_bound {T : ℝ} (hT : 0 < T) {v : ℝ³ → ℝ → ℝ³} {p : ℝ³ → ℝ → ℝ}
    (hns : ∀ x, ∀ t ∈ Ico 0 T, derivWithin (v x ·) (Ici 0) t + fderiv ℝ (v · t) x (v x t) =
      Δ (v · t) x - gradient (p · t) x)
    (hv : ContDiffOn ℝ ∞ (↿v) (univ ×ˢ Ico 0 T))
    (hp : ContDiffOn ℝ ∞ (↿p) (univ ×ˢ Ico 0 T))
    (hvper : ∀ t ∈ Ico 0 T, IsOnePeriodic (v · t))
    (hpper : ∀ t ∈ Ico 0 T, IsOnePeriodic (p · t))
    (hinv : ∀ t ∈ Ico 0 T, ∀ x : ℝ³, ∀ s : ℝ,
      v (x + s • EuclideanSpace.single (2 : Fin 3) 1) t = v x t) :
    ∃ M : ℝ, ∀ x, ∀ t ∈ Ico 0 T, |v x t 2| ≤ M := by
  have hpv := pressure_vertical hns hp hpper hinv
  set e : ℝ³ := EuclideanSpace.single (2 : Fin 3) (1 : ℝ) with he
  obtain ⟨Mp, hMp⟩ := functional_bound hT (innerSL ℝ e) hns hv hvper (fun x t ht => by
    rw [innerSL_apply_apply, grad_inner]
    exact hpv x t ht)
  obtain ⟨Mn, hMn⟩ := functional_bound hT (innerSL ℝ (-e)) hns hv hvper (fun x t ht => by
    rw [innerSL_apply_apply, grad_inner, map_neg, hpv x t ht, neg_zero])
  refine ⟨max Mp Mn, fun x t ht => ?_⟩
  have h1 := hMp x t ht
  have h2 := hMn x t ht
  simp only [innerSL_apply_apply, inner_neg_left, he, EuclideanSpace.inner_single_left, map_one,
    one_mul] at h1 h2
  rw [abs_le]
  constructor
  · linarith [le_max_right Mp Mn]
  · linarith [le_max_left Mp Mn]

theorem main : H1 → H2 → H3 →
    OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R1_H2_R1.H1 := by
  intro h1 h2 h3 u₀ hu₀ T hT v p hsol _ _ hinv
  obtain ⟨Ω, hΩ⟩ := h1 u₀ hu₀ T hT v p hsol hinv
  obtain ⟨C, hC, hBS⟩ := h2
  obtain ⟨E₀, -, hE₀⟩ := h3 u₀ hu₀ T hT v p hsol
  obtain ⟨hns, hdiv, -, hv, hp, hvper, hpper⟩ := hsol
  obtain ⟨M₃, hM₃⟩ := vertical_bound hT hns hv hp hvper hpper hinv
  refine ⟨Real.sqrt (C * (E₀ + Ω ^ 2) + M₃ ^ 2), fun x t ht => ?_⟩
  have hw : (v x t 0) ^ 2 + (v x t 1) ^ 2 ≤
      C * ((∫ y in ({z : ℝ³ | ∀ i : Fin 3, z i ∈ Icc (0 : ℝ) 1} : Set ℝ³), ‖v y t‖ ^ 2) +
        Ω ^ 2) :=
    hBS (v · t) (slice_x hv ht) (hvper t ht) (hinv t ht) (fun y => hdiv y t ht) Ω
      (fun y => hΩ y t ht) x
  have hCE : C * ((∫ y in ({z : ℝ³ | ∀ i : Fin 3, z i ∈ Icc (0 : ℝ) 1} : Set ℝ³),
      ‖v y t‖ ^ 2) + Ω ^ 2) ≤ C * (E₀ + Ω ^ 2) :=
    mul_le_mul_of_nonneg_left (by linarith [hE₀ t ht]) hC
  have h3' : (v x t 2) ^ 2 ≤ M₃ ^ 2 := by
    have := abs_le.1 (hM₃ x t ht)
    exact sq_le_sq' this.1 this.2
  have hnorm : ‖v x t‖ ^ 2 = (v x t 0) ^ 2 + (v x t 1) ^ 2 + (v x t 2) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs]
  rw [← Real.sqrt_sq (norm_nonneg (v x t))]
  exact Real.sqrt_le_sqrt (by rw [hnorm]; linarith)

end OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R1_H2_R1_H1_R1
