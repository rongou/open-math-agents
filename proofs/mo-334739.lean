import OMAStatements.S_mo_334739
import Mathlib

namespace OMA.MO334739

open Filter Topology Set

/-- Grönwall comparison of an exact and an approximate solution on `[0, X]`. -/
lemma core {X B η F : ℝ} (hX : 0 ≤ X) (hB : 0 ≤ B) (hη : 0 ≤ η) (hF : 0 ≤ F)
    (f f' g g' : ℝ → ℂ) (a b : ℝ → ℝ)
    (hf : ∀ y, HasDerivAt f (f' y) y) (hf' : ∀ y, HasDerivAt f' (-((a y : ℝ) : ℂ) * f y) y)
    (hg : ∀ y, HasDerivAt g (g' y) y) (hgc : Continuous g')
    (hg' : ∀ y ∈ Ico 0 X, ∃ r > 0, ∀ z ∈ Ioo y (y + r),
      HasDerivAt g' (-((b y : ℝ) : ℂ) * g z) z)
    (hbB : ∀ y ∈ Ico 0 X, |b y| ≤ B) (hab : ∀ y ∈ Ico 0 X, |b y - a y| ≤ η)
    (hfF : ∀ y ∈ Ico 0 X, ‖f y‖ ≤ F)
    (h0 : g 0 = f 0) (h0' : g' 0 = f' 0) :
    ‖g X - f X‖ ≤ gronwallBound 0 (1 + B) (η * F) X := by
  have hgcont : Continuous g := continuous_iff_continuousAt.2 fun y => (hg y).continuousAt
  have hfcont : Continuous f := continuous_iff_continuousAt.2 fun y => (hf y).continuousAt
  have hf'cont : Continuous f' := continuous_iff_continuousAt.2 fun y => (hf' y).continuousAt
  have hg'R : ∀ y ∈ Ico 0 X, HasDerivWithinAt g' (-((b y : ℝ) : ℂ) * g y) (Ici y) y := by
    intro y hy
    obtain ⟨r, hr, hd⟩ := hg' y hy
    apply hasDerivWithinAt_Ici_of_tendsto_deriv (s := Ioo y (y + r))
    · intro z hz; exact (hd z hz).differentiableAt.differentiableWithinAt
    · exact hgc.continuousAt.continuousWithinAt
    · exact Ioo_mem_nhdsGT (by linarith)
    · have ht : Tendsto (fun z => -((b y : ℝ) : ℂ) * g z) (𝓝[>] y) (𝓝 (-((b y : ℝ) : ℂ) * g y)) :=
        ((continuous_const.mul hgcont).tendsto y).mono_left nhdsWithin_le_nhds
      apply ht.congr'
      filter_upwards [Ioo_mem_nhdsGT (show y < y + r by linarith)] with z hz
      exact (hd z hz).deriv.symm
  set W : ℝ → ℂ × ℂ := fun y => (g y - f y, g' y - f' y) with hW
  set W' : ℝ → ℂ × ℂ := fun y => (g' y - f' y, -((b y : ℝ) : ℂ) * g y - -((a y : ℝ) : ℂ) * f y)
    with hW'
  have hWc : ContinuousOn W (Icc 0 X) :=
    ((hgcont.sub hfcont).prodMk (hgc.sub hf'cont)).continuousOn
  have hWd : ∀ y ∈ Ico 0 X, HasDerivWithinAt W (W' y) (Ici y) y := by
    intro y hy
    exact ((hg y).hasDerivWithinAt.sub (hf y).hasDerivWithinAt).prodMk
      ((hg'R y hy).sub (hf' y).hasDerivWithinAt)
  have hbound : ∀ y ∈ Ico 0 X, ‖W' y‖ ≤ (1 + B) * ‖W y‖ + η * F := by
    intro y hy
    have e1 : ‖g y - f y‖ ≤ ‖W y‖ := norm_fst_le (W y)
    have e2 : ‖g' y - f' y‖ ≤ ‖W y‖ := norm_snd_le (W y)
    have key : -((b y : ℝ) : ℂ) * g y - -((a y : ℝ) : ℂ) * f y
        = -((b y : ℝ) : ℂ) * (g y - f y) - ((b y - a y : ℝ) : ℂ) * f y := by push_cast; ring
    have n2 : ‖-((b y : ℝ) : ℂ) * g y - -((a y : ℝ) : ℂ) * f y‖ ≤ B * ‖W y‖ + η * F := by
      rw [key]
      calc _ ≤ ‖-((b y : ℝ) : ℂ) * (g y - f y)‖ + ‖((b y - a y : ℝ) : ℂ) * f y‖ := norm_sub_le _ _
        _ = |b y| * ‖g y - f y‖ + |b y - a y| * ‖f y‖ := by
            rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Complex.norm_real,
              Real.norm_eq_abs, Real.norm_eq_abs]
        _ ≤ B * ‖W y‖ + η * F := by
            gcongr
            · exact hbB y hy
            · exact hab y hy
            · exact hfF y hy
    have hWn := norm_nonneg (W y)
    have hηF : 0 ≤ η * F := mul_nonneg hη hF
    show max ‖g' y - f' y‖ ‖-((b y : ℝ) : ℂ) * g y - -((a y : ℝ) : ℂ) * f y‖ ≤ _
    apply max_le
    · nlinarith
    · nlinarith
  have h := norm_le_gronwallBound_of_norm_deriv_right_le hWc hWd
    (show ‖W 0‖ ≤ 0 by simp [hW, h0, h0']) hbound X ⟨hX, le_rfl⟩
  rw [sub_zero] at h
  exact le_trans (norm_fst_le (W X)) h

/-- Uniform continuity on a neighbourhood of `[-X, X]`. -/
lemma unif (p : ℝ → ℝ) (hp : Continuous p) (X : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, δ ≤ 1 ∧ ∀ s t : ℝ, |t| ≤ X → |s - t| < δ → |p s - p t| ≤ η := by
  have hK : IsCompact (Icc (-X - 1) (X + 1)) := isCompact_Icc
  have hu := hK.uniformContinuousOn_of_continuous hp.continuousOn
  rw [Metric.uniformContinuousOn_iff] at hu
  obtain ⟨δ₀, hδ₀, hδ⟩ := hu η hη
  refine ⟨min δ₀ 1, lt_min hδ₀ one_pos, min_le_right _ _, fun s t ht hst => ?_⟩
  have h1 : |s - t| < δ₀ := lt_of_lt_of_le hst (min_le_left _ _)
  have h2 : |s - t| < 1 := lt_of_lt_of_le hst (min_le_right _ _)
  rw [abs_le] at ht
  rw [abs_lt] at h2
  have hs : s ∈ Icc (-X - 1) (X + 1) := ⟨by linarith, by linarith⟩
  have ht' : t ∈ Icc (-X - 1) (X + 1) := ⟨by linarith, by linarith⟩
  have := hδ s hs t ht' (by rw [Real.dist_eq]; exact h1)
  rw [Real.dist_eq] at this
  exact this.le

/-- Boundedness on a neighbourhood of `[-X, X]`. -/
lemma bdd (p : ℝ → ℝ) (hp : Continuous p) (X : ℝ) :
    ∃ B ≥ 0, ∀ s : ℝ, |s| ≤ X + 1 → |p s| ≤ B := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := -X - 1) (b := X + 1)).exists_bound_of_continuousOn
    hp.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun s hs => ?_⟩
  rw [abs_le] at hs
  have := hC s ⟨by linarith, by linarith⟩
  rw [Real.norm_eq_abs] at this
  exact le_trans this (le_max_left _ _)

lemma bddC (u : ℝ → ℂ) (hu : Continuous u) (X : ℝ) :
    ∃ F ≥ 0, ∀ s : ℝ, |s| ≤ X → ‖u s‖ ≤ F := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := -X) (b := X)).exists_bound_of_continuousOn
    hu.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun s hs => ?_⟩
  rw [abs_le] at hs
  exact le_trans (hC s ⟨hs.1, hs.2⟩) (le_max_left _ _)

lemma off_grid {Δ z : ℝ} (hΔ : 0 < Δ) {k : ℤ} (h1 : k * Δ < z) (h2 : z < (k + 1) * Δ) :
    ∀ m : ℤ, z ≠ m * Δ := by
  intro m hm
  have e1 : (k : ℝ) < m := by
    by_contra hcon; rw [not_lt] at hcon
    have : (m : ℝ) * Δ ≤ k * Δ := mul_le_mul_of_nonneg_right hcon hΔ.le
    linarith
  have e2 : (m : ℝ) < k + 1 := by
    by_contra hcon; rw [not_lt] at hcon
    have : ((k : ℝ) + 1) * Δ ≤ m * Δ := mul_le_mul_of_nonneg_right hcon hΔ.le
    linarith
  have e1' : k < m := by exact_mod_cast e1
  have e2' : m < k + 1 := by exact_mod_cast e2
  omega

lemma floor_cell {Δ z : ℝ} (hΔ : 0 < Δ) {k : ℤ} (h1 : k * Δ ≤ z) (h2 : z < (k + 1) * Δ) :
    ⌊z / Δ⌋ = k := by
  rw [Int.floor_eq_iff]
  constructor
  · rw [le_div_iff₀ hΔ]; exact h1
  · rw [div_lt_iff₀ hΔ]; exact h2

lemma floor_props {Δ : ℝ} (hΔ : 0 < Δ) (y : ℝ) :
    (⌊y / Δ⌋ : ℝ) * Δ ≤ y ∧ y < ((⌊y / Δ⌋ : ℝ) + 1) * Δ := by
  have hk1 : (⌊y / Δ⌋ : ℝ) ≤ y / Δ := Int.floor_le _
  have hk2 : y / Δ < ⌊y / Δ⌋ + 1 := Int.lt_floor_add_one _
  exact ⟨by rwa [le_div_iff₀ hΔ] at hk1, by rwa [div_lt_iff₀ hΔ] at hk2⟩

lemma ceil_props {Δ : ℝ} (hΔ : 0 < Δ) (t : ℝ) :
    (((⌈t / Δ⌉ - 1 : ℤ) : ℝ)) * Δ < t ∧ t ≤ ((((⌈t / Δ⌉ - 1 : ℤ) : ℝ)) + 1) * Δ := by
  have hk1 : (⌈t / Δ⌉ : ℝ) - 1 < t / Δ := by linarith [Int.ceil_lt_add_one (t / Δ)]
  have hk2 : t / Δ ≤ ⌈t / Δ⌉ := Int.le_ceil _
  push_cast
  exact ⟨by rwa [lt_div_iff₀ hΔ] at hk1, by rw [sub_add_cancel]; rwa [div_le_iff₀ hΔ] at hk2⟩

lemma alg {C ω : ℝ} (hC : C ≠ 0) {v w : ℂ}
    (h : -((ω : ℂ) ^ 2) * w = ((C : ℝ) : ℂ) ^ 2 * v) : v = -(((ω ^ 2 / C ^ 2 : ℝ)) : ℂ) * w := by
  have hC' : ((C : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hC
  push_cast
  field_simp
  linear_combination -h

end OMA.MO334739

open Filter Topology Set in
theorem OMA.solution : type_of% @OMA.S_mo_334739.main := by
  intro c ω hc hcpos u U hu hsol hU x
  set p : ℝ → ℝ := fun y => ω ^ 2 / c y ^ 2 with hp
  have hpc : Continuous p := by
    apply Continuous.div continuous_const (hc.pow 2)
    intro y; exact (pow_pos (hcpos y) 2).ne'
  have hu2 : ∀ y, HasDerivAt (deriv u) (-((p y : ℝ) : ℂ) * u y) y := by
    intro y
    obtain ⟨v, hv, hv2⟩ := hsol y (notMem_empty y)
    have e := OMA.MO334739.alg (C := c y) (hcpos y).ne' hv2
    rw [e] at hv; exact hv
  have hu1 : ∀ y, HasDerivAt u (deriv u y) y := fun y => (hu y).hasDerivAt
  have hUd : ∀ Δ > 0, ∀ y, HasDerivAt (U Δ) (deriv (U Δ) y) y := fun Δ hΔ y =>
    (((hU Δ hΔ).1.differentiable one_ne_zero) y).hasDerivAt
  have hUc : ∀ Δ > 0, Continuous (deriv (U Δ)) := fun Δ hΔ =>
    (hU Δ hΔ).1.continuous_deriv le_rfl
  have hU2 : ∀ Δ : ℝ, Δ > 0 → ∀ z : ℝ, (∀ k : ℤ, z ≠ k * Δ) →
      HasDerivAt (deriv (U Δ)) (-((p (⌊z / Δ⌋ * Δ) : ℝ) : ℂ) * U Δ z) z := by
    intro Δ hΔ z hz
    obtain ⟨v, hv, hv2⟩ := (hU Δ hΔ).2.1 z (by rintro ⟨k, hk⟩; exact hz k hk)
    have e := OMA.MO334739.alg (C := OMA.S_mo_334739.cApprox c Δ z) (hcpos _).ne' hv2
    rw [e] at hv; exact hv
  have hu0 := fun Δ (hΔ : Δ > 0) => (hU Δ hΔ).2.2.1
  have hu0' := fun Δ (hΔ : Δ > 0) => (hU Δ hΔ).2.2.2
  set X := |x| with hX
  obtain ⟨B, hB0, hB⟩ := OMA.MO334739.bdd p hpc X
  obtain ⟨F, hF0, hF⟩ := OMA.MO334739.bddC u
    (continuous_iff_continuousAt.2 fun y => (hu1 y).continuousAt) X
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  set K := 1 + B with hK
  have hKpos : 0 < K := by linarith
  set η := ε / (2 * (F + 1) * Real.exp (K * X)) with hη
  have hηpos : 0 < η := by positivity
  obtain ⟨δ, hδ, hδ1, hδp⟩ := OMA.MO334739.unif p hpc X hηpos
  refine ⟨δ, hδ, fun Δ hΔ hΔδ => ?_⟩
  have hΔ0 : 0 < Δ := hΔ
  rw [Real.dist_eq, sub_zero, abs_of_pos hΔ0] at hΔδ
  have hfinal : gronwallBound 0 K (η * F) X < ε := by
    rw [gronwallBound_of_K_ne_0 hKpos.ne']
    simp only [zero_mul, zero_add]
    have hexp : 1 ≤ Real.exp (K * X) := Real.one_le_exp (by positivity)
    calc η * F / K * (Real.exp (K * X) - 1) ≤ η * F * Real.exp (K * X) := by
          have h1 : η * F / K ≤ η * F := div_le_self (by positivity) (by linarith)
          have h2 : Real.exp (K * X) - 1 ≤ Real.exp (K * X) := by linarith
          exact mul_le_mul h1 h2 (by linarith) (by positivity)
      _ = ε * F / (2 * (F + 1)) := by rw [hη]; field_simp
      _ < ε := by rw [div_lt_iff₀ (by positivity)]; nlinarith
  rw [dist_eq_norm]
  rcases le_or_gt 0 x with hx | hx
  · have hXx : X = x := abs_of_nonneg hx
    have key := OMA.MO334739.core (X := x) (B := B) (η := η) (F := F) hx hB0 hηpos.le hF0
      u (deriv u) (U Δ) (deriv (U Δ)) p (fun y => p (⌊y / Δ⌋ * Δ))
      hu1 hu2 (hUd Δ hΔ0) (hUc Δ hΔ0) ?_ ?_ ?_ ?_ (hu0 Δ hΔ0) (hu0' Δ hΔ0)
    · rw [hXx] at hfinal; exact lt_of_le_of_lt key hfinal
    · intro y hy
      obtain ⟨hk1, hk2⟩ := OMA.MO334739.floor_props hΔ0 y
      refine ⟨((⌊y / Δ⌋ : ℝ) + 1) * Δ - y, by linarith, fun z hz => ?_⟩
      have hz1 : y < z := hz.1
      have hz2 : z < ((⌊y / Δ⌋ : ℝ) + 1) * Δ := by linarith [hz.2]
      have hfl : ⌊z / Δ⌋ = ⌊y / Δ⌋ := OMA.MO334739.floor_cell hΔ0 (by linarith) hz2
      have h := hU2 Δ hΔ0 z (OMA.MO334739.off_grid hΔ0 (by linarith) hz2)
      rw [hfl] at h
      exact h
    · intro y hy
      obtain ⟨hk1, hk2⟩ := OMA.MO334739.floor_props hΔ0 y
      apply hB
      rw [abs_le]; constructor <;> nlinarith [hy.1, hy.2]
    · intro y hy
      obtain ⟨hk1, hk2⟩ := OMA.MO334739.floor_props hΔ0 y
      apply hδp
      · rw [abs_of_nonneg hy.1]; linarith [hy.2]
      · rw [abs_lt]; constructor <;> nlinarith
    · intro y hy; exact hF y (by rw [abs_of_nonneg hy.1]; linarith [hy.2])
  · have hXx : X = -x := abs_of_neg hx
    have hx' : 0 ≤ -x := by linarith
    have key := OMA.MO334739.core (X := -x) (B := B) (η := η) (F := F) hx' hB0 hηpos.le hF0
      (fun y => u (-y)) (fun y => -(deriv u (-y))) (fun y => U Δ (-y))
      (fun y => -(deriv (U Δ) (-y))) (fun y => p (-y))
      (fun y => p (((⌈-y / Δ⌉ - 1 : ℤ) : ℝ) * Δ))
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · rw [hXx] at hfinal; simp only [neg_neg] at key; exact lt_of_le_of_lt key hfinal
    · intro y
      have h := (hu1 (-y)).scomp y (hasDerivAt_neg y)
      simpa [Function.comp_def] using h
    · intro y
      have h := ((hu2 (-y)).scomp y (hasDerivAt_neg y)).neg
      exact h.congr_deriv (by simp)
    · intro y
      have h := (hUd Δ hΔ0 (-y)).scomp y (hasDerivAt_neg y)
      simpa [Function.comp_def] using h
    · exact ((hUc Δ hΔ0).comp continuous_neg).neg
    · intro y hy
      obtain ⟨hk1, hk2⟩ := OMA.MO334739.ceil_props hΔ0 (-y)
      refine ⟨-y - ((⌈-y / Δ⌉ - 1 : ℤ) : ℝ) * Δ, by linarith, fun z hz => ?_⟩
      have hz1 : y < z := hz.1
      have hz2 : z < y + (-y - ((⌈-y / Δ⌉ - 1 : ℤ) : ℝ) * Δ) := hz.2
      have hc1 : ((⌈-y / Δ⌉ - 1 : ℤ) : ℝ) * Δ < -z := by linarith
      have hc2 : -z < ((((⌈-y / Δ⌉ - 1 : ℤ) : ℝ)) + 1) * Δ := by linarith
      have hfl : ⌊-z / Δ⌋ = ⌈-y / Δ⌉ - 1 := OMA.MO334739.floor_cell hΔ0 hc1.le hc2
      have h := hU2 Δ hΔ0 (-z) (OMA.MO334739.off_grid hΔ0 hc1 hc2)
      rw [hfl] at h
      have h' := (h.scomp z (hasDerivAt_neg z)).neg
      exact h'.congr_deriv (by simp)
    · intro y hy
      obtain ⟨hk1, hk2⟩ := OMA.MO334739.ceil_props hΔ0 (-y)
      apply hB
      rw [abs_le]; constructor <;> nlinarith [hy.1, hy.2]
    · intro y hy
      obtain ⟨hk1, hk2⟩ := OMA.MO334739.ceil_props hΔ0 (-y)
      apply hδp
      · rw [abs_neg, abs_of_nonneg hy.1]; linarith [hy.2]
      · rw [abs_lt]; constructor <;> nlinarith
    · intro y hy; exact hF (-y) (by rw [abs_neg, abs_of_nonneg hy.1]; linarith [hy.2])
    · simp [hu0 Δ hΔ0]
    · simp [hu0' Δ hΔ0]
