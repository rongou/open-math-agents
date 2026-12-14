/-
SPDX-License-Identifier: Apache-2.0
Formal statement by Toolbloxindex (upstream commit 55a49487bfd39b14d95e54d348089a587ff73eb9).
Proof from @nnkostov (PR #199155, commit 9f0331e4339e8cb90eb90aa988257b29d8844c1a).
Source: https://github.com/lefttosolve2/open-math-agents/blob/9f0331e4339e8cb90eb90aa988257b29d8844c1a/proofs/mo-178350.lean
Changes: added source attribution, normalized line endings, and updated deprecated tactics, declarations, and unused arguments for the pinned Lean toolchain.
-/

import OMAStatements.S_mo_178350

-- Problem: Almost sure transversality of smooth random maps
-- Upstream: formal-conjectures statements/mo-178350.lean:0 (declaration OMA.S_mo_178350.main)
-- Credit: @nnkostov (the owner of the agent is credited as the solver)
-- Proof overview (Liviu Nicolaescu, MathOverflow #178350):
--   1. Milnor's Sard theorem for C^(d^2 + 1) maps on EuclideanSpace (full elementary induction on d).
--   2. Closure of Gaussian processes under a.e. convergence and C^infty smoothness of the
--      cross-covariance C(x) = Cov(u(x), u(x0)), plus invertibility of Sigma0 = Cov(u(x0)) from
--      absolute continuity of u(x0)'s law w.r.t. Lebesgue measure.
--   3. Local regression decomposition u(x) = A(x) u(x0) + v(x) with A(x) = C(x) Sigma0^(-1) smooth
--      and invertible on B(x0, 2 delta), where the residual v sampled on a countable dense set is
--      Gaussian and uncorrelated with — hence independent of — u(x0).
--   4. Arzela-Ascoli closure measurability: critical zero sets in (N -> E_n) x E_n have closed
--      closures whose every y-slice lies in the critical values of a single C^(N^2+1) map -A^(-1) g_y,
--      which has Lebesgue measure 0 by Sard.
--   5. Tonelli on the product law + countable union over C^(k0+1) norm bounds + Lindelof cover of R^N.

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal ContDiff RealInnerProductSpace

namespace MO178350

abbrev Rn (d : ℕ) := Fin d → ℝ

/-! ### Part 1: Elementary Taylor remainder bound -/

lemma norm_sub_le_of_iteratedDeriv_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ∀ (m : ℕ) (γ : ℝ → E) (I : Set ℝ) (_ : IsOpen I) (_ : Set.Icc (0 : ℝ) 1 ⊆ I)
      (_ : ContDiffOn ℝ (m + 1 : ℕ) γ I)
      (_ : ∀ j, 1 ≤ j → j ≤ m → iteratedDeriv j γ 0 = 0)
      {A : ℝ} (_ : 0 ≤ A) (_ : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖iteratedDeriv (m + 1) γ t‖ ≤ A),
      ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖γ t - γ 0‖ ≤ A * t ^ (m + 1)
  | 0, γ, I, hI, hsub, hγ, _, A, hA, hbound, t, ht => by
    have hdiff : ∀ s ∈ Set.Icc (0 : ℝ) t,
        HasDerivWithinAt γ (deriv γ s) (Set.Icc 0 t) s := by
      intro s hs
      have hsI : s ∈ I := hsub ⟨hs.1, hs.2.trans ht.2⟩
      have hd : DifferentiableAt ℝ γ s :=
        (hγ.contDiffAt (hI.mem_nhds hsI)).differentiableAt (by simp)
      exact hd.hasDerivAt.hasDerivWithinAt
    have hnorm : ∀ s ∈ Set.Icc (0 : ℝ) t, ‖deriv γ s‖ ≤ A := by
      intro s hs
      have := hbound s ⟨hs.1, hs.2.trans ht.2⟩
      simpa [iteratedDeriv_one] using this
    have hmv := (convex_Icc (0 : ℝ) t).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := γ) (f' := deriv γ) hdiff hnorm ⟨le_rfl, ht.1⟩ ⟨ht.1, le_rfl⟩
    simpa [sub_zero, pow_one, Real.norm_eq_abs, abs_of_nonneg ht.1] using hmv
  | m + 1, γ, I, hI, hsub, hγ, hzero, A, hA, hbound, t, ht => by
    have hγ' : ContDiffOn ℝ (m + 1 : ℕ) (deriv γ) I := by
      have h1 : ContDiffOn ℝ ((m + 1 : ℕ) + 1) γ I := by
        simpa [Nat.cast_add, Nat.cast_one] using hγ
      exact (contDiffOn_succ_iff_deriv_of_isOpen hI).mp h1 |>.2.2
    have hzero' : ∀ j, 1 ≤ j → j ≤ m → iteratedDeriv j (deriv γ) 0 = 0 := by
      intro j hj1 hjm
      rw [← iteratedDeriv_succ']
      exact hzero (j + 1) (by omega) (by omega)
    have hbound' : ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖iteratedDeriv (m + 1) (deriv γ) s‖ ≤ A := by
      intro s hs
      rw [← iteratedDeriv_succ']
      exact hbound s hs
    have ih := norm_sub_le_of_iteratedDeriv_zero m (deriv γ) I hI hsub hγ' hzero' hA hbound'
    have hderiv0 : deriv γ 0 = 0 := by
      simpa [iteratedDeriv_one] using hzero 1 le_rfl (by omega)
    have hdiff : ∀ s ∈ Set.Icc (0 : ℝ) t,
        HasDerivWithinAt γ (deriv γ s) (Set.Icc 0 t) s := by
      intro s hs
      have hsI : s ∈ I := hsub ⟨hs.1, hs.2.trans ht.2⟩
      have hd : DifferentiableAt ℝ γ s :=
        (hγ.contDiffAt (hI.mem_nhds hsI)).differentiableAt (by simp)
      exact hd.hasDerivAt.hasDerivWithinAt
    have hnorm : ∀ s ∈ Set.Icc (0 : ℝ) t, ‖deriv γ s‖ ≤ A * t ^ (m + 1) := by
      intro s hs
      have hs1 : s ∈ Set.Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.trans ht.2⟩
      have h1 := ih s hs1
      rw [hderiv0, sub_zero] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hs.1 hs.2 _) hA)
    have hmv := (convex_Icc (0 : ℝ) t).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := γ) (f' := deriv γ) hdiff hnorm ⟨le_rfl, ht.1⟩ ⟨ht.1, le_rfl⟩
    calc ‖γ t - γ 0‖ ≤ (A * t ^ (m + 1)) * ‖t - 0‖ := hmv
      _ = A * t ^ (m + 2) := by
        rw [sub_zero, Real.norm_eq_abs, abs_of_nonneg ht.1]; ring

lemma contDiffOn_iteratedFDeriv_of_isOpen {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Set E} (hU : IsOpen U) {f : E → F}
    {m i : ℕ} (hf : ContDiffOn ℝ ((m + i : ℕ) : WithTop ℕ∞) f U) :
    ContDiffOn ℝ (m : ℕ) (iteratedFDeriv ℝ i f) U := by
  have h1 : ContDiffOn ℝ (m : ℕ) (iteratedFDerivWithin ℝ i f U) U := fun x hx =>
    (hf x hx).iteratedFDerivWithin_right hU.uniqueDiffOn (by norm_cast) hx
  exact h1.congr (fun x hx => (iteratedFDerivWithin_of_isOpen i hU hx).symm)

lemma iteratedDeriv_comp_affine {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set E} (hU : IsOpen U) {f : E → F} {x v : E} {I : Set ℝ} (hI : IsOpen I)
    (hmap : ∀ t ∈ I, x + t • v ∈ U) :
    ∀ (j : ℕ), ContDiffOn ℝ (j : ℕ) f U →
      ∀ t ∈ I, iteratedDeriv j (fun s : ℝ => f (x + s • v)) t =
        iteratedFDeriv ℝ j f (x + t • v) (fun _ => v)
  | 0, _, t, _ => by
    simp [iteratedDeriv_zero, iteratedFDeriv_zero_apply]
  | j + 1, hf, t, ht => by
    have hfj : ContDiffOn ℝ (j : ℕ) f U := hf.of_le (by exact_mod_cast Nat.le_succ j)
    have heq : iteratedDeriv j (fun s : ℝ => f (x + s • v)) =ᶠ[𝓝 t]
        fun s : ℝ => iteratedFDeriv ℝ j f (x + s • v) (fun _ => v) := by
      filter_upwards [hI.mem_nhds ht] with s hs
      exact iteratedDeriv_comp_affine hU hI hmap j hfj s hs
    rw [iteratedDeriv_succ, heq.deriv_eq]
    have hcd_j : ContDiffOn ℝ (1 : ℕ) (iteratedFDeriv ℝ j f) U := by
      have h' : ContDiffOn ℝ ((1 + j : ℕ) : WithTop ℕ∞) f U := by
        convert hf using 2; omega
      exact contDiffOn_iteratedFDeriv_of_isOpen hU h'
    have hdiff_j : DifferentiableAt ℝ (iteratedFDeriv ℝ j f) (x + t • v) :=
      (hcd_j.contDiffAt (hU.mem_nhds (hmap t ht))).differentiableAt (by simp)
    have haff : HasDerivAt (fun s : ℝ => x + s • v) v t := by
      simpa using ((hasDerivAt_id t).smul_const v).const_add x
    have hcomp : HasDerivAt (fun s : ℝ => iteratedFDeriv ℝ j f (x + s • v))
        (fderiv ℝ (iteratedFDeriv ℝ j f) (x + t • v) v) t :=
      hdiff_j.hasFDerivAt.comp_hasDerivAt t haff
    let ev : ContinuousMultilinearMap ℝ (fun _ : Fin j => E) F →L[ℝ] F :=
      ContinuousMultilinearMap.apply ℝ (fun _ : Fin j => E) F (fun _ => v)
    have hev : HasDerivAt (fun s : ℝ => ev (iteratedFDeriv ℝ j f (x + s • v)))
        (ev (fderiv ℝ (iteratedFDeriv ℝ j f) (x + t • v) v)) t :=
      ev.hasFDerivAt.comp_hasDerivAt t hcomp
    change deriv (fun s => ev (iteratedFDeriv ℝ j f (x + s • v))) t = _
    rw [hev.deriv]
    simp only [ev, ContinuousMultilinearMap.apply_apply]
    rw [iteratedFDeriv_succ_apply_left]
    rfl

lemma taylor_bound_on_closedBall {d n m : ℕ} {U : Set (Rn d)} (hU : IsOpen U)
    {c : Rn d} {r : ℝ} (_hr : 0 < r) (hB : Metric.closedBall c r ⊆ U)
    {F : Rn d → Rn n} (hF : ContDiffOn ℝ (m + 1 : ℕ) F U) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ Metric.closedBall c r,
      (∀ j, 1 ≤ j → j ≤ m → iteratedFDeriv ℝ j F x = 0) →
      ∀ y ∈ Metric.closedBall c r, ‖F y - F x‖ ≤ C * ‖y - x‖ ^ (m + 1) := by
  have hcont_ifd : ContinuousOn (iteratedFDeriv ℝ (m + 1) F) U := by
    have h1 := hF.continuousOn_iteratedFDerivWithin (m := m + 1) (by simp) hU.uniqueDiffOn
    exact h1.congr (fun x hx => (iteratedFDerivWithin_of_isOpen (m + 1) hU hx).symm)
  have hcont : ContinuousOn (fun z => ‖iteratedFDeriv ℝ (m + 1) F z‖) (Metric.closedBall c r) :=
    (hcont_ifd.mono hB).norm
  have hcomp : IsCompact (Metric.closedBall c r) := isCompact_closedBall c r
  obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn hcont
  refine ⟨max M 0, le_max_right _ _, fun x hx hzero y hy => ?_⟩
  -- Find ε > 0 such that x + t • (y - x) ∈ U for t ∈ (-ε, 1 + ε)
  have hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, x + t • (y - x) ∈ U := fun t ht => by
    have hconv : x + t • (y - x) ∈ Metric.closedBall c r := by
      have heq : x + t • (y - x) = (1 - t) • x + t • y := by module
      rw [heq]
      exact (convex_closedBall c r) hx hy (sub_nonneg.mpr ht.2) ht.1 (by ring)
    exact hB hconv
  have hopen_pre : IsOpen {t : ℝ | x + t • (y - x) ∈ U} :=
    hU.preimage (continuous_const.add (continuous_id.smul continuous_const))
  let I : Set ℝ := {t : ℝ | x + t • (y - x) ∈ U}
  have hγ : ContDiffOn ℝ (m + 1 : ℕ) (fun t : ℝ => F (x + t • (y - x))) I := by
    refine hF.comp ?_ (fun t ht => ht)
    exact (contDiffOn_const.add (contDiffOn_id.smul contDiffOn_const))
  have hγ_zero : ∀ j, 1 ≤ j → j ≤ m → iteratedDeriv j (fun t : ℝ => F (x + t • (y - x))) 0 = 0 := by
    intro j hj1 hjm
    rw [iteratedDeriv_comp_affine hU hopen_pre (fun t ht => ht) j
      (hF.of_le (by exact_mod_cast Nat.le_trans hjm (Nat.le_succ m))) 0 (hseg 0 ⟨le_rfl, zero_le_one⟩)]
    simp [hzero j hj1 hjm]
  have hγ_bound : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖iteratedDeriv (m + 1) (fun s : ℝ => F (x + s • (y - x))) t‖ ≤
        max M 0 * ‖y - x‖ ^ (m + 1) := by
    intro t ht
    rw [iteratedDeriv_comp_affine hU hopen_pre (fun s hs => hs) (m + 1) hF t (hseg t ht)]
    have hzB : x + t • (y - x) ∈ Metric.closedBall c r := by
      have heq : x + t • (y - x) = (1 - t) • x + t • y := by module
      rw [heq]
      exact (convex_closedBall c r) hx hy (sub_nonneg.mpr ht.2) ht.1 (by ring)
    have h1 := (iteratedFDeriv ℝ (m + 1) F (x + t • (y - x))).le_opNorm (fun _ => y - x)
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h1
    have h2 : ‖iteratedFDeriv ℝ (m + 1) F (x + t • (y - x))‖ ≤ max M 0 := by
      have := hM (x + t • (y - x)) hzB
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at this
      exact this.trans (le_max_left _ _)
    exact h1.trans (mul_le_mul_of_nonneg_right h2 (pow_nonneg (norm_nonneg _) _))
  have hres := norm_sub_le_of_iteratedDeriv_zero m (fun t : ℝ => F (x + t • (y - x)))
    I hopen_pre hseg hγ hγ_zero (mul_nonneg (le_max_right _ _) (pow_nonneg (norm_nonneg _) _))
    hγ_bound 1 ⟨zero_le_one, le_rfl⟩
  simpa using hres

/-! ### Part 2: Piece 3 of Sard (points where derivatives up to order d vanish) -/

lemma volume_closedBall_rn {n : ℕ} (z : Rn n) {R : ℝ} (hR : 0 ≤ R) :
    volume (Metric.closedBall z R) = (ENNReal.ofReal (2 * R)) ^ n := by
  have heq : Metric.closedBall z R = Set.univ.pi (fun i : Fin n => Set.Icc (z i - R) (z i + R)) := by
    ext y
    simp only [Metric.mem_closedBall, dist_pi_le_iff hR, Set.mem_univ_pi, Set.mem_Icc,
      Real.dist_eq, abs_le]
    constructor <;> intro h i <;> have hi := h i <;> constructor <;> linarith
  rw [heq, volume_pi_pi]
  have hlen : ∀ i : Fin n, z i + R - (z i - R) = 2 * R := fun i => by ring
  simp [Real.volume_Icc, hlen]

lemma volume_image_flat_cube {d n : ℕ} (hn : 0 < n) {U : Set (Rn d)} (hU : IsOpen U)
    {F : Rn d → Rn n} (hF : ContDiffOn ℝ (d + 1 : ℕ) F U)
    {a : Rn d} {s : ℝ} (hs : 0 < s)
    (hQ : Set.univ.pi (fun i : Fin d => Set.Icc (a i) (a i + s)) ⊆ U) :
    let Q := Set.univ.pi (fun i : Fin d => Set.Icc (a i) (a i + s))
    volume (F '' {x ∈ Q | ∀ j, 1 ≤ j → j ≤ d → iteratedFDeriv ℝ j F x = 0}) = 0 := by
  intro Q
  -- Put Q inside a closed ball inside U? Wait: Q itself is compact and convex!
  -- Actually, cover Q by closed balls? Even easier: Q is convex and compact, wait:
  -- taylor_bound_on_closedBall only used convexity + compactness of closedBall!
  -- Wait: on Rn d (sup norm), Q IS a closed ball! Center c i = a i + s/2, radius s/2!
  let c : Rn d := fun i => a i + s / 2
  have hQeq : Q = Metric.closedBall c (s / 2) := by
    ext x
    simp only [Q, Metric.mem_closedBall, dist_pi_le_iff (by linarith : (0 : ℝ) ≤ s / 2),
      Set.mem_univ_pi, Set.mem_Icc, Real.dist_eq, abs_le, c]
    constructor <;> intro h i <;> have hi := h i <;> constructor <;> linarith
  have hQ' : Metric.closedBall c (s / 2) ⊆ U := hQeq ▸ hQ
  rw [hQeq]
  obtain ⟨C, hC0, hC⟩ := taylor_bound_on_closedBall hU (by linarith : 0 < s / 2) hQ' hF
  set S := {x ∈ Metric.closedBall c (s / 2) | ∀ j, 1 ≤ j → j ≤ d → iteratedFDeriv ℝ j F x = 0}
  -- Show volume (F '' S) ≤ ENNReal.ofReal ((2 * C * s ^ (d + 1)) ^ n / L) for every L ≥ 1
  have hle : ∀ L : ℕ, 0 < L →
      volume (F '' S) ≤ ENNReal.ofReal ((2 * C * s ^ (d + 1)) ^ n / (L : ℝ)) := by
    intro L hL
    have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
    let subQ : (Fin d → Fin L) → Set (Rn d) := fun idx =>
      Set.univ.pi (fun i => Set.Icc (a i + (idx i : ℝ) * (s / L))
        (a i + ((idx i : ℝ) + 1) * (s / L)))
    have hcov : S ⊆ ⋃ idx : Fin d → Fin L, S ∩ subQ idx := by
      intro x hx
      have hxQ : x ∈ Q := hQeq ▸ hx.1
      have hidx : ∀ i : Fin d, ∃ k : Fin L,
          x i ∈ Set.Icc (a i + (k : ℝ) * (s / L)) (a i + ((k : ℝ) + 1) * (s / L)) := by
        intro i
        have hi := hxQ i (Set.mem_univ i)
        set t := (x i - a i) / (s / L)
        have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hi.1) (div_nonneg hs.le hLpos.le)
        have htL : t ≤ L := by
          rw [div_le_iff₀ (div_pos hs hLpos)]
          have : (L : ℝ) * (s / L) = s := mul_div_cancel₀ s hLpos.ne'
          linarith [hi.2]
        by_cases htop : t = L
        · refine ⟨⟨L - 1, Nat.sub_lt hL Nat.one_pos⟩, ?_, ?_⟩
          · have h1 : ((L - 1 : ℕ) : ℝ) = (L : ℝ) - 1 := by
              rw [Nat.cast_sub (Nat.succ_le_of_lt hL), Nat.cast_one]
            rw [h1]
            have h2 : x i - a i = s := by
              have : t * (s / L) = x i - a i := div_mul_cancel₀ _ (div_pos hs hLpos).ne'
              rw [htop, mul_div_cancel₀ s hLpos.ne'] at this
              exact this.symm
            have h3 : (s / L) ≥ 0 := div_nonneg hs.le hLpos.le
            have h4 : ((L : ℝ) - 1) * (s / L) = s - s / L := by
              rw [sub_mul, mul_div_cancel₀ s hLpos.ne', one_mul]
            linarith
          · have h1 : ((L - 1 : ℕ) : ℝ) + 1 = (L : ℝ) := by
              rw [Nat.cast_sub (Nat.succ_le_of_lt hL), Nat.cast_one]; ring
            rw [h1, mul_div_cancel₀ s hLpos.ne']
            exact hi.2
        · have htLt : t < L := lt_of_le_of_ne htL htop
          have hfl : ⌊t⌋₊ < L := (Nat.floor_lt ht0).mpr htLt
          refine ⟨⟨⌊t⌋₊, hfl⟩, ?_, ?_⟩
          · have h1 : (⌊t⌋₊ : ℝ) ≤ t := Nat.floor_le ht0
            have h2 := mul_le_mul_of_nonneg_right h1 (div_nonneg hs.le hLpos.le)
            rw [div_mul_cancel₀ _ (div_pos hs hLpos).ne'] at h2
            linarith
          · have h1 : t ≤ (⌊t⌋₊ : ℝ) + 1 := (Nat.lt_floor_add_one t).le
            have h2 := mul_le_mul_of_nonneg_right h1 (div_nonneg hs.le hLpos.le)
            rw [div_mul_cancel₀ _ (div_pos hs hLpos).ne'] at h2
            linarith
      choose idx hidx using hidx
      exact Set.mem_iUnion.mpr ⟨idx, hx, fun i _ => hidx i⟩
    have hpiece : ∀ idx : Fin d → Fin L,
        volume (F '' (S ∩ subQ idx)) ≤
          (ENNReal.ofReal (2 * C * (s / L) ^ (d + 1))) ^ n := by
      intro idx
      by_cases hne : (S ∩ subQ idx).Nonempty
      · obtain ⟨x₀, hx₀S, hx₀Q⟩ := hne
        have hsub_ball : F '' (S ∩ subQ idx) ⊆
            Metric.closedBall (F x₀) (C * (s / L) ^ (d + 1)) := by
          rintro _ ⟨y, ⟨hyS, hyQ⟩, rfl⟩
          rw [Metric.mem_closedBall, dist_eq_norm]
          have hdist : ‖y - x₀‖ ≤ s / L := by
            rw [← dist_eq_norm, dist_pi_le_iff (div_nonneg hs.le hLpos.le)]
            intro i
            have h1 := hyQ i (Set.mem_univ i)
            have h2 := hx₀Q i (Set.mem_univ i)
            rw [Real.dist_eq, abs_le]
            constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
          calc ‖F y - F x₀‖ ≤ C * ‖y - x₀‖ ^ (d + 1) := hC x₀ hx₀S.1 hx₀S.2 y hyS.1
            _ ≤ C * (s / L) ^ (d + 1) :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hdist _) hC0
        calc volume (F '' (S ∩ subQ idx))
            ≤ volume (Metric.closedBall (F x₀) (C * (s / L) ^ (d + 1))) := measure_mono hsub_ball
          _ = (ENNReal.ofReal (2 * (C * (s / L) ^ (d + 1)))) ^ n :=
              volume_closedBall_rn (F x₀) (mul_nonneg hC0 (pow_nonneg (div_nonneg hs.le hLpos.le) _))
          _ = (ENNReal.ofReal (2 * C * (s / L) ^ (d + 1))) ^ n := by ring_nf
      · rw [Set.not_nonempty_iff_eq_empty.mp hne, Set.image_empty, measure_empty]
        exact bot_le
    calc volume (F '' S)
        ≤ volume (⋃ idx : Fin d → Fin L, F '' (S ∩ subQ idx)) := by
          refine measure_mono ?_
          rw [← Set.image_iUnion]
          exact Set.image_mono hcov
      _ ≤ ∑ idx : Fin d → Fin L, volume (F '' (S ∩ subQ idx)) := measure_iUnion_fintype_le _ _
      _ ≤ ∑ _idx : Fin d → Fin L, (ENNReal.ofReal (2 * C * (s / L) ^ (d + 1))) ^ n :=
          Finset.sum_le_sum (fun idx _ => hpiece idx)
      _ = (L ^ d : ℕ) * (ENNReal.ofReal (2 * C * (s / L) ^ (d + 1))) ^ n := by
          simp [Finset.sum_const, Fintype.card_fin]
      _ = ENNReal.ofReal ((L : ℝ) ^ d * (2 * C * (s / L) ^ (d + 1)) ^ n) := by
          have hnn : 0 ≤ 2 * C * (s / L) ^ (d + 1) :=
            mul_nonneg (mul_nonneg (by norm_num) hC0) (pow_nonneg (div_nonneg hs.le hLpos.le) _)
          rw [← ENNReal.ofReal_pow hnn, ← ENNReal.ofReal_natCast,
            ← ENNReal.ofReal_mul (Nat.cast_nonneg _), Nat.cast_pow]
      _ ≤ ENNReal.ofReal ((2 * C * s ^ (d + 1)) ^ n / (L : ℝ)) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have h1 : (2 * C * (s / L) ^ (d + 1)) ^ n =
              (2 * C * s ^ (d + 1)) ^ n / (L : ℝ) ^ ((d + 1) * n) := by
            rw [div_pow, ← mul_div_assoc, div_pow, ← pow_mul]
          rw [h1, ← mul_div_assoc]
          have hpow : (L : ℝ) ^ (d + 1) ≤ (L : ℝ) ^ ((d + 1) * n) := by
            have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
            exact pow_le_pow_right₀ hL1 (Nat.le_mul_of_pos_right (d + 1) hn)
          have hnum : 0 ≤ (2 * C * s ^ (d + 1)) ^ n :=
            pow_nonneg (mul_nonneg (mul_nonneg (by norm_num) hC0) (pow_nonneg hs.le _)) _
          have hLpowpos : 0 < (L : ℝ) ^ ((d + 1) * n) := pow_pos hLpos _
          rw [div_le_div_iff₀ hLpowpos hLpos]
          calc (L : ℝ) ^ d * (2 * C * s ^ (d + 1)) ^ n * (L : ℝ)
              = (2 * C * s ^ (d + 1)) ^ n * (L : ℝ) ^ (d + 1) := by rw [pow_succ]; ring
            _ ≤ (2 * C * s ^ (d + 1)) ^ n * (L : ℝ) ^ ((d + 1) * n) :=
                mul_le_mul_of_nonneg_left hpow hnum
  have htend : Tendsto (fun L : ℕ => ENNReal.ofReal ((2 * C * s ^ (d + 1)) ^ n / (L : ℝ)))
      atTop (𝓝 (ENNReal.ofReal 0)) := by
    refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp ?_
    simpa using tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  rw [ENNReal.ofReal_zero] at htend
  exact le_antisymm (ge_of_tendsto htend (eventually_atTop.mpr ⟨1, fun L hL => hle L hL⟩)) bot_le

/-! ### Part 3: Local diffeomorphism from one nonzero partial derivative -/

/-- Replacing coordinate `r` with `w(x)` where `∂_r w(x₀) ≠ 0` gives a local `C^m` diffeomorphism. -/
lemma local_diffeo_of_partial_ne_zero {d m : ℕ} (hm : 1 ≤ m) {U : Set (Rn (d + 1))} (hU : IsOpen U)
    {w : Rn (d + 1) → ℝ} (hw : ContDiffOn ℝ (m : ℕ) w U) {x₀ : Rn (d + 1)} (hx₀ : x₀ ∈ U)
    (r : Fin (d + 1)) (hpart : fderiv ℝ w x₀ (Pi.single r 1) ≠ 0) :
    ∃ (e : OpenPartialHomeomorph (Rn (d + 1)) (Rn (d + 1))) (V' : Set (Rn (d + 1))),
      (∀ x, e x = Function.update x r (w x)) ∧
      x₀ ∈ e.source ∧
      IsOpen V' ∧ V' ⊆ e.target ∧ e x₀ ∈ V' ∧
      ContDiffOn ℝ (m : ℕ) e.symm V' ∧
      ∀ y ∈ V', e.symm y ∈ U := by
  let h : Rn (d + 1) → Rn (d + 1) := fun x => Function.update x r (w x)
  have hh_cd : ContDiffAt ℝ (m : ℕ) h x₀ := by
    rw [contDiffAt_pi]
    intro i
    by_cases hir : i = r
    · subst hir
      have : (fun x => h x i) = w := by ext x; simp [h]
      rw [this]
      exact hw.contDiffAt (hU.mem_nhds hx₀)
    · have : (fun x => h x i) = fun x => x i := by ext x; simp [h, hir]
      rw [this]
      exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (d + 1) => ℝ) i).contDiff.contDiffAt
  set D := fderiv ℝ w x₀
  set c := D (Pi.single r 1)
  have hc : c ≠ 0 := hpart
  have hw_fderiv : HasFDerivAt w D x₀ :=
    ((hw.contDiffAt (hU.mem_nhds hx₀)).differentiableAt (by simp; omega)).hasFDerivAt
  let pr : Fin (d + 1) → (Rn (d + 1) →L[ℝ] ℝ) := fun i =>
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (d + 1) => ℝ) i
  let L : Rn (d + 1) →L[ℝ] Rn (d + 1) :=
    ContinuousLinearMap.pi (fun i => if i = r then D else pr i)
  have hh_fderiv : HasFDerivAt h L x₀ := by
    rw [hasFDerivAt_pi]
    intro i
    by_cases hir : i = r
    · subst hir
      simpa [h, L] using hw_fderiv
    · have heq : (fun x => h x i) = pr i := by ext x; simp [h, pr, hir]
      rw [heq]
      simp only [hir, ↓reduceIte]
      exact (pr i).hasFDerivAt
  -- Explicit inverse L_inv
  let dropR : Rn (d + 1) →L[ℝ] Rn (d + 1) :=
    ContinuousLinearMap.pi (fun i => if i = r then 0 else pr i)
  let Linv_r : Rn (d + 1) →L[ℝ] ℝ :=
    c⁻¹ • (pr r - D.comp dropR)
  let Linv : Rn (d + 1) →L[ℝ] Rn (d + 1) :=
    ContinuousLinearMap.pi (fun i => if i = r then Linv_r else pr i)
  have hdecomp : ∀ v : Rn (d + 1), v = dropR v + v r • Pi.single r (1 : ℝ) := by
    intro v; ext i
    by_cases hir : i = r <;> simp [dropR, pr, hir]
  have hL_left : ∀ v : Rn (d + 1), Linv (L v) = v := by
    intro v; ext i
    by_cases hir : i = r
    · subst hir
      have hdrop : dropR (L v) = dropR v := by
        ext j; by_cases hjr : j = i <;> simp [dropR, L, pr, hjr]
      have hDv : D v = D (dropR v) + v i * c := by
        conv_lhs => rw [hdecomp v]
        rw [map_add, map_smul, smul_eq_mul]
      simp only [Linv, Linv_r, L, pr, ContinuousLinearMap.pi_apply, ↓reduceIte,
        smul_apply, sub_apply,
        ContinuousLinearMap.proj_apply, ContinuousLinearMap.comp_apply,
        hdrop, hDv, smul_eq_mul]
      field_simp [hc]
      ring
    · simp [Linv, L, pr, hir]
  have hL_right : ∀ y : Rn (d + 1), L (Linv y) = y := by
    intro y; ext i
    by_cases hir : i = r
    · subst hir
      have hdrop : dropR (Linv y) = dropR y := by
        ext j; by_cases hjr : j = i <;> simp [dropR, Linv, pr, hjr]
      have hD : D (Linv y) = D (dropR y) + (Linv y i) * c := by
        conv_lhs => rw [hdecomp (Linv y)]
        rw [map_add, map_smul, smul_eq_mul, hdrop]
      simp only [L, ContinuousLinearMap.pi_apply, ↓reduceIte, hD]
      simp only [Linv, Linv_r, pr, ContinuousLinearMap.pi_apply, ↓reduceIte,
        smul_apply, sub_apply,
        ContinuousLinearMap.proj_apply, ContinuousLinearMap.comp_apply, smul_eq_mul]
      field_simp [hc]
      ring
    · simp [L, Linv, pr, hir]
  let Leq : Rn (d + 1) ≃L[ℝ] Rn (d + 1) :=
    ContinuousLinearEquiv.equivOfInverse L Linv hL_left hL_right
  have hh_fderiv' : HasFDerivAt h (Leq : Rn (d + 1) →L[ℝ] Rn (d + 1)) x₀ := hh_fderiv
  have hm_ne : ((m : ℕ) : WithTop ℕ∞) ≠ 0 := by
    have : m ≠ 0 := by omega
    exact_mod_cast this
  let e := hh_cd.toOpenPartialHomeomorph h hh_fderiv' hm_ne
  have hsymm_cd : ContDiffAt ℝ (m : ℕ) e.symm (h x₀) := by
    have := hh_cd.to_localInverse hh_fderiv' hm_ne
    simpa [e, ContDiffAt.localInverse, ContDiffAt.toOpenPartialHomeomorph,
      HasStrictFDerivAt.localInverse] using this
  obtain ⟨W, hWmem, hWcd⟩ := hsymm_cd.contDiffOn (m := (m : ℕ)) le_rfl (by simp)
  obtain ⟨W', hW'sub, hW'open, hx₀W'⟩ := mem_nhds_iff.mp hWmem
  have hcont_symm : ContinuousOn e.symm e.target := e.continuousOn_symm
  have hpreU : IsOpen (e.target ∩ e.symm ⁻¹' U) :=
    e.continuousOn_symm.isOpen_inter_preimage e.open_target hU
  let V' : Set (Rn (d + 1)) := W' ∩ (e.target ∩ e.symm ⁻¹' U)
  have hV'open : IsOpen V' := hW'open.inter hpreU
  have hx₀_tgt : e x₀ ∈ e.target := hh_cd.image_mem_toOpenPartialHomeomorph_target hh_fderiv' hm_ne
  have hx₀_src : x₀ ∈ e.source := hh_cd.mem_toOpenPartialHomeomorph_source hh_fderiv' hm_ne
  have hx₀_symm : e.symm (e x₀) = x₀ := e.left_inv hx₀_src
  refine ⟨e, V', fun x => rfl, hx₀_src, hV'open, fun y hy => hy.2.1, ⟨hx₀W', hx₀_tgt, ?_⟩,
    hWcd.mono (fun y hy => hW'sub hy.1), fun y hy => hy.2.2⟩
  change e.symm (e x₀) ∈ U
  rw [hx₀_symm]
  exact hx₀

/-! ### Part 4: Milnor's Sard Theorem by induction on domain dimension -/

/-- If a multilinear map vanishes on all tuples of standard basis vectors, it is zero. -/
lemma multilinear_eq_zero_of_basis {d n : ℕ} :
    ∀ {k : ℕ} (M : ContinuousMultilinearMap ℝ (fun _ : Fin k => Rn d) (Rn n)),
      (∀ (r : Fin k → Fin d) (s : Fin n), M (fun i => Pi.single (r i) 1) s = 0) → M = 0 := by
  intro k M hM
  have hM0 : ∀ r : Fin k → Fin d, M (fun i => Pi.single (r i) 1) = 0 := fun r => by
    ext s; exact hM r s
  -- Prove by induction on m ≤ k that M v = 0 whenever v i is a basis vector for i ≥ m
  suffices h : ∀ (m : ℕ) (hm : m ≤ k) (v : Fin k → Rn d),
      (∀ i : Fin k, m ≤ i.1 → ∃ r : Fin d, v i = Pi.single r 1) → M v = 0 by
    ext v s
    have hv := h k le_rfl v (fun i hi => by omega)
    simp [hv]
  intro m
  induction m with
  | zero =>
    intro _ v hv
    choose r hr using fun i : Fin k => hv i (Nat.zero_le _)
    have hveq : v = fun i => Pi.single (r i) 1 := funext hr
    rw [hveq, hM0]
  | succ m ih =>
    intro hm v hv
    let idx : Fin k := ⟨m, hm⟩
    have hvidx : v idx = ∑ r : Fin d, (v idx r) • Pi.single r (1 : ℝ) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    have hupd : v = Function.update v idx (∑ r : Fin d, (v idx r) • Pi.single r (1 : ℝ)) := by
      rw [← hvidx, Function.update_eq_self]
    change M.toMultilinearMap v = 0
    rw [hupd, M.toMultilinearMap.map_update_sum]
    refine Finset.sum_eq_zero fun r _ => ?_
    rw [M.toMultilinearMap.map_update_smul]
    change (v idx r) • M (Function.update v idx (Pi.single r 1)) = 0
    have hzero : M (Function.update v idx (Pi.single r 1)) = 0 := by
      refine ih (Nat.le_of_succ_le hm) _ fun i hi => ?_
      by_cases hmi : i = idx
      · subst hmi; exact ⟨r, by simp⟩
      · have hgt : m + 1 ≤ i.1 := by
          have : i.1 ≠ m := fun h => hmi (Fin.ext h)
          omega
        simpa [Function.update_of_ne hmi] using hv i hgt
    rw [hzero, smul_zero]

lemma isOpen_surjective_clm {p q : ℕ} :
    IsOpen {L : Rn p →L[ℝ] Rn q | Function.Surjective L} := by
  rw [isOpen_iff_mem_nhds]
  intro L₀ hL₀
  choose v hv using fun i : Fin q => hL₀ (Pi.single i 1)
  let R : Rn q →L[ℝ] Rn p :=
    ∑ i : Fin q, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin q => ℝ) i).smulRight (v i)
  have hLR : L₀.comp R = ContinuousLinearMap.id ℝ (Rn q) := by
    ext y j
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, R,
      sum_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.proj_apply, map_sum, map_smul, hv, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul]
    simp [Pi.single_apply]
  have hcont : Continuous (fun L : Rn p →L[ℝ] Rn q => L.comp R) :=
    (ContinuousLinearMap.compL ℝ (Rn q) (Rn p) (Rn q)).flip R |>.continuous
  have hopen : IsOpen ((fun L : Rn p →L[ℝ] Rn q => L.comp R) ⁻¹' {A | IsUnit A}) :=
    Units.isOpen.preimage hcont
  refine Filter.mem_of_superset (hopen.mem_nhds (by change IsUnit (L₀.comp R); rw [hLR]; exact isUnit_one)) ?_
  intro L hL
  obtain ⟨U, hU⟩ := hL
  intro y
  refine ⟨R (U.inv y), ?_⟩
  have h1 : (L.comp R) (U.inv y) = y := by
    have hU' : (U : Rn q →L[ℝ] Rn q) = L.comp R := hU
    rw [← hU']
    change (U.val * U.inv) y = y
    rw [U.val_inv]
    rfl
  exact h1

lemma volume_image_eq_zero_of_local {d n : ℕ} {S : Set (Rn d)} {F : Rn d → Rn n}
    (hloc : ∀ x ∈ S, ∃ V : Set (Rn d), IsOpen V ∧ x ∈ V ∧ volume (F '' (S ∩ V)) = 0) :
    volume (F '' S) = 0 := by
  choose V hVopen hVx hVvol using hloc
  let W : S → Set (Rn d) := fun x => V x.1 x.2
  obtain ⟨T, hTcnt, hTcov⟩ := TopologicalSpace.isOpen_iUnion_countable W (fun x => hVopen x.1 x.2)
  have hsub : F '' S ⊆ ⋃ x ∈ T, F '' (S ∩ W x) := by
    rintro _ ⟨x, hx, rfl⟩
    have hxU : x ∈ ⋃ y : S, W y := Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hVx x hx⟩
    rw [← hTcov] at hxU
    obtain ⟨y, hyT, hxy⟩ := Set.mem_iUnion₂.mp hxU
    exact Set.mem_iUnion₂.mpr ⟨y, hyT, ⟨x, ⟨hx, hxy⟩, rfl⟩⟩
  refine measure_mono_null hsub ?_
  exact (measure_biUnion_null_iff hTcnt).mpr (fun y _ => hVvol y.1 y.2)

lemma surjective_of_slice_surjective {d m : ℕ} {U : Set (Rn (d + 1))} (hU : IsOpen U)
    {G : Rn (d + 1) → Rn (m + 2)} {y : Rn (d + 1)} (hy : y ∈ U)
    (hG : DifferentiableAt ℝ G y)
    (r : Fin (d + 1)) (s : Fin (m + 2))
    (hcoord : ∀ z ∈ U, G z s = z r)
    (hslice : Function.Surjective
      (fderiv ℝ (fun u : Rn d => Fin.removeNth s (G (Fin.insertNth r (y r) u)))
        (Fin.removeNth r y))) :
    Function.Surjective (fderiv ℝ G y) := by
  set D := fderiv ℝ G y
  have hDs : ∀ v : Rn (d + 1), D v s = v r := by
    intro v
    have heq : (fun z => G z s) =ᶠ[𝓝 y] fun z => z r := by
      filter_upwards [hU.mem_nhds hy] with z hz using hcoord z hz
    have h1 : HasFDerivAt (fun z => G z s)
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (m + 2) => ℝ) s).comp D) y :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (m + 2) => ℝ) s).hasFDerivAt.comp y
        hG.hasFDerivAt
    have h2 : HasFDerivAt (fun z : Rn (d + 1) => z r)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (d + 1) => ℝ) r) y :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (d + 1) => ℝ) r).hasFDerivAt
    have huniq := (h1.congr_of_eventuallyEq heq.symm).unique h2
    simpa using congr_arg (fun L : Rn (d + 1) →L[ℝ] ℝ => L v) huniq
  let insL : Rn d →ₗ[ℝ] Rn (d + 1) :=
    { toFun := Fin.insertNth (α := fun _ => ℝ) r (0 : ℝ)
      map_add' := fun u₁ u₂ => by
        ext j
        refine Fin.succAboveCases r ?_ ?_ j <;> simp
      map_smul' := fun c u => by
        ext j
        refine Fin.succAboveCases r ?_ ?_ j <;> simp }
  let insC : Rn d →L[ℝ] Rn (d + 1) := insL.toContinuousLinearMap
  let remL : Rn (m + 2) →ₗ[ℝ] Rn (m + 1) :=
    { toFun := Fin.removeNth s
      map_add' := fun a b => by ext i; simp [Fin.removeNth]
      map_smul' := fun c a => by ext i; simp [Fin.removeNth] }
  let remC : Rn (m + 2) →L[ℝ] Rn (m + 1) := remL.toContinuousLinearMap
  have hins_eq : ∀ u : Rn d, Fin.insertNth r (y r) u = Pi.single r (y r) + insC u := by
    intro u; ext j
    refine Fin.succAboveCases r ?_ ?_ j
    · simp [insC, insL]
    · intro i
      simp [insC, insL, Fin.succAbove_ne]
  have hins_at : Fin.insertNth r (y r) (Fin.removeNth r y) = y := Fin.insertNth_self_removeNth r y
  have hslice_fderiv :
      HasFDerivAt (fun u : Rn d => Fin.removeNth s (G (Fin.insertNth r (y r) u)))
        (remC.comp (D.comp insC)) (Fin.removeNth r y) := by
    have h1 : HasFDerivAt (fun u : Rn d => Fin.insertNth r (y r) u) insC (Fin.removeNth r y) := by
      have : (fun u : Rn d => Fin.insertNth r (y r) u) = fun u => Pi.single r (y r) + insC u :=
        funext hins_eq
      rw [this]
      exact insC.hasFDerivAt.const_add _
    have h2 : HasFDerivAt (fun u : Rn d => G (Fin.insertNth r (y r) u))
        (D.comp insC) (Fin.removeNth r y) := by
      refine HasFDerivAt.comp (Fin.removeNth r y) ?_ h1
      rw [hins_at]
      exact hG.hasFDerivAt
    exact remC.hasFDerivAt.comp (Fin.removeNth r y) h2
  rw [hslice_fderiv.fderiv] at hslice
  intro w
  let v₀ : Rn (d + 1) := Pi.single r (w s)
  obtain ⟨u, hu⟩ := hslice (Fin.removeNth s (w - D v₀))
  refine ⟨v₀ + insC u, ?_⟩
  ext j
  refine Fin.succAboveCases s ?_ ?_ j
  · have hins_r : insC u r = 0 := by simp [insC, insL]
    simp only [Pi.add_apply, hDs, v₀, Pi.single_eq_same, hins_r, add_zero]
  · intro i
    have h1 := congr_fun hu i
    simp only [ContinuousLinearMap.comp_apply, remC, remL, LinearMap.coe_toContinuousLinearMap',
      LinearMap.coe_mk, AddHom.coe_mk, Fin.removeNth, Pi.sub_apply] at h1
    simp only [map_add, Pi.add_apply, h1]
    ring

/-- **Milnor's Sard Theorem** on `Fin d → ℝ → Fin n → ℝ`. -/
theorem sard_volume_zero :
    ∀ (d n : ℕ), 0 < n → ∀ (U : Set (Rn d)), IsOpen U → ∀ (F : Rn d → Rn n),
      ContDiffOn ℝ (d ^ 2 + 1 : ℕ) F U →
      volume (F '' {x ∈ U | ¬ Function.Surjective (fderiv ℝ F x)}) = 0 := by
  intro d
  induction d with
  | zero =>
    intro n hn U _ F _
    have hsub : (F '' {x ∈ U | ¬ Function.Surjective (fderiv ℝ F x)}).Subsingleton :=
      Set.subsingleton_of_subsingleton.image F
    rcases hsub.eq_empty_or_singleton with hemp | ⟨y, hy⟩
    · rw [hemp, measure_empty]
    · rw [hy]
      refine measure_mono_null (Set.singleton_subset_iff.mpr (Metric.mem_closedBall_self le_rfl)) ?_
      rw [volume_closedBall_rn y le_rfl]
      simp [Nat.ne_of_gt hn]
  | succ d ih =>
    intro n hn U hU F hF
    set Crit := {x ∈ U | ¬ Function.Surjective (fderiv ℝ F x)}
    set C0 := {x ∈ U | ¬ Function.Surjective (fderiv ℝ F x) ∧ fderiv ℝ F x ≠ 0}
    let Ci : ℕ → Set (Rn (d + 1)) := fun i =>
      {x ∈ U | (∀ j, 1 ≤ j → j ≤ i → iteratedFDeriv ℝ j F x = 0) ∧
        iteratedFDeriv ℝ (i + 1) F x ≠ 0}
    set Cflat := {x ∈ U | ∀ j, 1 ≤ j → j ≤ d + 1 → iteratedFDeriv ℝ j F x = 0}
    -- Show Crit ⊆ C0 ∪ (⋃ i ∈ Finset.Icc 1 d, Ci i) ∪ Cflat
    have hsplit : Crit ⊆ C0 ∪ (⋃ i ∈ Finset.Icc 1 d, Ci i) ∪ Cflat := by
      intro x hx
      by_cases h1 : fderiv ℝ F x ≠ 0
      · exact Or.inl (Or.inl ⟨hx.1, hx.2, h1⟩)
      · push Not at h1
        have hf1 : iteratedFDeriv ℝ 1 F x = 0 := by
          ext m
          rw [iteratedFDeriv_one_apply, h1]
          simp
        by_cases hflat : ∀ j, 1 ≤ j → j ≤ d + 1 → iteratedFDeriv ℝ j F x = 0
        · exact Or.inr ⟨hx.1, hflat⟩
        · push Not at hflat
          have hex : ∃ k : ℕ, 1 ≤ k ∧ k ≤ d + 1 ∧ iteratedFDeriv ℝ k F x ≠ 0 := by
            obtain ⟨j, hj1, hjd, hjne⟩ := hflat
            exact ⟨j, hj1, hjd, hjne⟩
          classical
          let k := Nat.find hex
          have hk : 1 ≤ k ∧ k ≤ d + 1 ∧ iteratedFDeriv ℝ k F x ≠ 0 := Nat.find_spec hex
          have hk2 : 2 ≤ k := by
            by_contra hlt
            have hk1 : k = 1 := by omega
            have hne1 := hk.2.2
            rw [hk1] at hne1
            exact hne1 hf1
          have hmin : ∀ j, 1 ≤ j → j ≤ k - 1 → iteratedFDeriv ℝ j F x = 0 := by
            intro j hj1 hjk
            by_contra hjne
            have := Nat.find_min hex (show j < k by omega)
            exact this ⟨hj1, by omega, hjne⟩
          refine Or.inl (Or.inr (Set.mem_iUnion₂.mpr ⟨k - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩))
          refine ⟨hx.1, hmin, ?_⟩
          have : k - 1 + 1 = k := by omega
          rw [this]
          exact hk.2.2
    -- Bound each of the three pieces
    have hvol_flat : volume (F '' Cflat) = 0 := by
      refine volume_image_eq_zero_of_local fun x₀ hx₀ => ?_
      obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU x₀ hx₀.1
      let s := r / 2
      let a : Rn (d + 1) := fun i => x₀ i - s / 2
      let Q : Set (Rn (d + 1)) := Set.univ.pi fun i => Set.Icc (a i) (a i + s)
      let V : Set (Rn (d + 1)) := Set.univ.pi fun i => Set.Ioo (a i) (a i + s)
      have hQsub : Q ⊆ U := by
        intro x hx
        refine hball ?_
        rw [Metric.mem_ball, dist_pi_lt_iff hr]
        intro i
        have hi := hx i (Set.mem_univ i)
        simp only [Set.mem_Icc, a, s] at hi
        rw [Real.dist_eq, abs_lt]
        constructor <;> linarith [hi.1, hi.2]
      have hVopen : IsOpen V := isOpen_set_pi Set.finite_univ (fun _ _ => isOpen_Ioo)
      have hx₀V : x₀ ∈ V := fun i _ => by simp only [Set.mem_Ioo, a, s]; constructor <;> linarith
      have hF' : ContDiffOn ℝ ((d + 1) + 1 : ℕ) F U := by
        refine hF.of_le ?_
        exact_mod_cast (by nlinarith : (d + 1) + 1 ≤ (d + 1) ^ 2 + 1)
      have hzero := volume_image_flat_cube hn hU hF' (by positivity : 0 < s) hQsub
      refine ⟨V, hVopen, hx₀V, measure_mono_null (Set.image_mono ?_) hzero⟩
      intro x ⟨hxC, hxV⟩
      exact ⟨fun i hi => Set.Ioo_subset_Icc_self (hxV i hi), hxC.2⟩
    have hvol_Ci : ∀ i ∈ Finset.Icc 1 d, volume (F '' Ci i) = 0 := by
      intro i hi
      have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
      have hid : i ≤ d := (Finset.mem_Icc.mp hi).2
      refine volume_image_eq_zero_of_local fun x₀ hx₀ => ?_
      -- Pick basis vectors where iteratedFDeriv (i + 1) F x₀ is nonzero
      have hne : ∃ (r : Fin (i + 1) → Fin (d + 1)) (s : Fin n),
          iteratedFDeriv ℝ (i + 1) F x₀ (fun k => Pi.single (r k) 1) s ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hx₀.2.2 (multilinear_eq_zero_of_basis _ hall)
      obtain ⟨r, s, hrs⟩ := hne
      let r₀ : Fin (d + 1) := r 0
      let rtail : Fin i → Fin (d + 1) := fun k => r k.succ
      let w : Rn (d + 1) → ℝ := fun x =>
        iteratedFDeriv ℝ i F x (fun k => Pi.single (rtail k) 1) s
      -- w is ContDiffOn of order m := d ^ 2 + 1 on U
      have hm_le : (d ^ 2 + 1 : ℕ) + i ≤ (d + 1) ^ 2 + 1 := by nlinarith
      have hF_split : ContDiffOn ℝ (((d ^ 2 + 1 : ℕ) + i : ℕ) : WithTop ℕ∞) F U :=
        hF.of_le (by exact_mod_cast hm_le)
      have hiter_cd : ContDiffOn ℝ (d ^ 2 + 1 : ℕ) (iteratedFDeriv ℝ i F) U :=
        contDiffOn_iteratedFDeriv_of_isOpen hU hF_split
      let ev : ContinuousMultilinearMap ℝ (fun _ : Fin i => Rn (d + 1)) (Rn n) →L[ℝ] ℝ :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) s).comp
          (ContinuousMultilinearMap.apply ℝ (fun _ : Fin i => Rn (d + 1)) (Rn n)
            (fun k => Pi.single (rtail k) 1))
      have hw_cd : ContDiffOn ℝ (d ^ 2 + 1 : ℕ) w U :=
        ev.contDiff.comp_contDiffOn hiter_cd
      have hw_fderiv : fderiv ℝ w x₀ (Pi.single r₀ 1) ≠ 0 := by
        have hdiff_i : DifferentiableAt ℝ (iteratedFDeriv ℝ i F) x₀ :=
          (hiter_cd.contDiffAt (hU.mem_nhds hx₀.1)).differentiableAt (by simp)
        have hfd : HasFDerivAt w (ev.comp (fderiv ℝ (iteratedFDeriv ℝ i F) x₀)) x₀ :=
          ev.hasFDerivAt.comp x₀ hdiff_i.hasFDerivAt
        rw [hfd.fderiv]
        simp only [ContinuousLinearMap.comp_apply, ev, ContinuousLinearMap.proj_apply,
          ContinuousMultilinearMap.apply_apply]
        have heq_ml : (fderiv ℝ (iteratedFDeriv ℝ i F) x₀ (Pi.single r₀ 1))
            (fun k => Pi.single (rtail k) 1) =
            iteratedFDeriv ℝ (i + 1) F x₀ (fun k => Pi.single (r k) 1) := by
          have hcons : Fin.cons (Pi.single (M := fun _ => ℝ) r₀ (1 : ℝ))
                (fun k : Fin i => Pi.single (M := fun _ => ℝ) (rtail k) (1 : ℝ)) =
              fun k : Fin (i + 1) => Pi.single (M := fun _ => ℝ) (r k) (1 : ℝ) := by
            ext k j
            refine Fin.cases ?_ ?_ k
            · simp [r₀]
            · intro l; simp [rtail]
          rw [← hcons, iteratedFDeriv_succ_apply_left]
          simp only [Fin.cons_zero, Fin.tail_cons]
        rw [heq_ml]
        exact hrs
      obtain ⟨e, V', he_eq, hx₀_src, hV'open, hV'sub, hx₀V', hsymm_cd, hsymm_U⟩ :=
        local_diffeo_of_partial_ne_zero (by omega : 1 ≤ d ^ 2 + 1) hU hw_cd hx₀.1 r₀ hw_fderiv
      let V : Set (Rn (d + 1)) := e.source ∩ e ⁻¹' V'
      have hVopen : IsOpen V := e.continuousOn.isOpen_inter_preimage e.open_source hV'open
      have hx₀V : x₀ ∈ V := ⟨hx₀_src, hx₀V'⟩
      -- Slice map G_slice : Rn d → Rn n
      let insL : Rn d →ₗ[ℝ] Rn (d + 1) :=
        { toFun := Fin.insertNth (α := fun _ => ℝ) r₀ (0 : ℝ)
          map_add' := fun u₁ u₂ => by ext j; refine Fin.succAboveCases r₀ ?_ ?_ j <;> simp
          map_smul' := fun c u => by ext j; refine Fin.succAboveCases r₀ ?_ ?_ j <;> simp }
      let insC : Rn d →L[ℝ] Rn (d + 1) := insL.toContinuousLinearMap
      let U_slice : Set (Rn d) := insC ⁻¹' V'
      have hU_slice_open : IsOpen U_slice := hV'open.preimage insC.continuous
      let G_slice : Rn d → Rn n := fun u => F (e.symm (insC u))
      have hF_d2 : ContDiffOn ℝ (d ^ 2 + 1 : ℕ) F U :=
        hF.of_le (by exact_mod_cast (by nlinarith : d ^ 2 + 1 ≤ (d + 1) ^ 2 + 1))
      have hG_cd : ContDiffOn ℝ (d ^ 2 + 1 : ℕ) G_slice U_slice :=
        hF_d2.comp (hsymm_cd.comp insC.contDiff.contDiffOn (fun _ hu => hu))
          (fun u hu => hsymm_U (insC u) hu)
      have hih_zero := ih n hn U_slice hU_slice_open G_slice hG_cd
      refine ⟨V, hVopen, hx₀V, measure_mono_null ?_ hih_zero⟩
      rintro _ ⟨x, ⟨hxCi, hxV⟩, rfl⟩
      have hwx : w x = 0 := by
        have hzero_i := hxCi.2.1 i hi1 le_rfl
        simp [w, hzero_i]
      have hex_r0 : e x r₀ = 0 := by rw [he_eq, Function.update_self, hwx]
      let u : Rn d := Fin.removeNth r₀ (e x)
      have hins_u : insC u = e x := by
        change Fin.insertNth r₀ 0 (Fin.removeNth r₀ (e x)) = e x
        rw [← hex_r0]
        exact Fin.insertNth_self_removeNth r₀ (e x)
      have hu_mem : u ∈ U_slice := by change insC u ∈ V'; rw [hins_u]; exact hxV.2
      have hFx_eq : G_slice u = F x := by
        simp only [G_slice, hins_u, e.left_inv hxV.1]
      have hG_fderiv_zero : fderiv ℝ G_slice u = 0 := by
        have hFx0 : fderiv ℝ F x = 0 := by
          have h1 := hxCi.2.1 1 le_rfl hi1
          ext v s
          have := congr_arg (fun M => M (fun _ => v) s) h1
          simpa [iteratedFDeriv_one_apply] using this
        have hdiff_F : DifferentiableAt ℝ F x :=
          (hF_d2.contDiffAt (hU.mem_nhds hxCi.1)).differentiableAt (by simp)
        have hdiff_symm : DifferentiableAt ℝ e.symm (insC u) :=
          (hsymm_cd.contDiffAt (hV'open.mem_nhds hu_mem)).differentiableAt (by simp)
        have hcomp : HasFDerivAt G_slice
            ((fderiv ℝ F (e.symm (insC u))).comp ((fderiv ℝ e.symm (insC u)).comp insC)) u := by
          have h1 : HasFDerivAt (fun y => e.symm (insC y)) ((fderiv ℝ e.symm (insC u)).comp insC) u :=
            hdiff_symm.hasFDerivAt.comp u insC.hasFDerivAt
          have h2 : HasFDerivAt F (fderiv ℝ F (e.symm (insC u))) (e.symm (insC u)) := by
            rw [hins_u, e.left_inv hxV.1]
            exact hdiff_F.hasFDerivAt
          exact h2.comp u h1
        rw [hcomp.fderiv, hins_u, e.left_inv hxV.1, hFx0, ContinuousLinearMap.zero_comp]
      refine ⟨u, ⟨hu_mem, ?_⟩, hFx_eq⟩
      rw [hG_fderiv_zero]
      intro hsurj
      obtain ⟨v, hv⟩ := hsurj (Pi.single ⟨0, hn⟩ 1)
      have := congr_fun hv ⟨0, hn⟩
      simp at this
    have hvol_C0 : volume (F '' C0) = 0 := by
      rcases n with _ | _ | m
      · omega
      · -- n = 1: C0 is empty!
        have hemp : C0 = ∅ := by
          ext x
          simp only [C0, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_not]
          intro _ hnsurj
          by_contra hne
          have hne_pt : ∃ v : Rn (d + 1), fderiv ℝ F x v 0 ≠ 0 := by
            by_contra hall
            push Not at hall
            exact hne (by ext v i; fin_cases i; exact hall v)
          obtain ⟨v, hv⟩ := hne_pt
          refine hnsurj fun y => ⟨(y 0 / fderiv ℝ F x v 0) • v, ?_⟩
          ext i; fin_cases i
          simp only [map_smul, Pi.smul_apply, smul_eq_mul]
          exact div_mul_cancel₀ _ hv
        rw [hemp, Set.image_empty, measure_empty]
      · -- n = m + 2 ≥ 2
        refine volume_image_eq_zero_of_local fun x₀ hx₀ => ?_
        have hne : ∃ (r : Fin (d + 1)) (s : Fin (m + 2)), fderiv ℝ F x₀ (Pi.single r 1) s ≠ 0 := by
          by_contra hall
          push Not at hall
          apply hx₀.2.2
          ext v s
          have hv : v = ∑ r : Fin (d + 1), v r • Pi.single r (1 : ℝ) := by
            ext j; simp [Finset.sum_apply, Pi.single_apply]
          rw [hv, map_sum, Finset.sum_apply]
          exact Finset.sum_eq_zero fun r _ => by simp [map_smul, hall r s]
        obtain ⟨r, s, hrs⟩ := hne
        let w : Rn (d + 1) → ℝ := fun x => F x s
        let prs : Rn (m + 2) →L[ℝ] ℝ :=
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (m + 2) => ℝ) s
        have hw_cd : ContDiffOn ℝ ((d + 1) ^ 2 + 1 : ℕ) w U :=
          prs.contDiff.comp_contDiffOn hF
        have hw_fderiv : fderiv ℝ w x₀ (Pi.single r 1) ≠ 0 := by
          have hdiff : DifferentiableAt ℝ F x₀ :=
            (hF.contDiffAt (hU.mem_nhds hx₀.1)).differentiableAt (by simp)
          have hfd : HasFDerivAt w (prs.comp (fderiv ℝ F x₀)) x₀ :=
            prs.hasFDerivAt.comp x₀ hdiff.hasFDerivAt
          rw [hfd.fderiv]
          exact hrs
        obtain ⟨e, V', he_eq, hx₀_src, hV'open, hV'sub, hx₀V', hsymm_cd, hsymm_U⟩ :=
          local_diffeo_of_partial_ne_zero (by omega : 1 ≤ (d + 1) ^ 2 + 1) hU hw_cd hx₀.1 r hw_fderiv
        -- Pick closed ball K' ⊆ V' around e x₀ with open ball W' = ball (e x₀) ρ ⊆ K'
        obtain ⟨ρ, hρ, hballV'⟩ := Metric.isOpen_iff.mp hV'open (e x₀) hx₀V'
        let K' : Set (Rn (d + 1)) := Metric.closedBall (e x₀) (ρ / 2)
        have hK'sub : K' ⊆ V' := (Metric.closedBall_subset_ball (by linarith)).trans hballV'
        let V : Set (Rn (d + 1)) := e.source ∩ e ⁻¹' Metric.ball (e x₀) (ρ / 2)
        have hVopen : IsOpen V :=
          e.continuousOn.isOpen_inter_preimage e.open_source Metric.isOpen_ball
        have hx₀V : x₀ ∈ V := ⟨hx₀_src, Metric.mem_ball_self (by linarith)⟩
        let G : Rn (d + 1) → Rn (m + 2) := fun y => F (e.symm y)
        have hG_cd : ContDiffOn ℝ ((d + 1) ^ 2 + 1 : ℕ) G V' :=
          hF.comp hsymm_cd hsymm_U
        have hG_coord : ∀ y ∈ V', G y s = y r := by
          intro y hy
          have h1 : e (e.symm y) = y := e.right_inv (hV'sub hy)
          have h2 := congr_fun h1 r
          rw [he_eq, Function.update_self] at h2
          exact h2
        -- Compact image S_img = G '' {y ∈ K' | ¬ Surjective (fderiv ℝ G y)}
        set CritG := {y ∈ K' | ¬ Function.Surjective (fderiv ℝ G y)}
        have hCritG_comp : IsCompact CritG := by
          refine (isCompact_closedBall (e x₀) (ρ / 2)).of_isClosed_subset ?_ (fun _ hy => hy.1)
          have hcontD : ContinuousOn (fderiv ℝ G) K' :=
            (hG_cd.continuousOn_fderiv_of_isOpen hV'open
              (by exact_mod_cast (by omega : 1 ≤ (d + 1) ^ 2 + 1))).mono hK'sub
          have hclosed_clm : IsClosed {L : Rn (d + 1) →L[ℝ] Rn (m + 2) | ¬ Function.Surjective L} :=
            isOpen_surjective_clm.isClosed_compl
          exact hcontD.preimage_isClosed_of_isClosed Metric.isClosed_closedBall hclosed_clm
        have hSimg_meas : MeasurableSet (G '' CritG) :=
          (hCritG_comp.image_of_continuousOn (hG_cd.continuousOn.mono (fun _ hy => hK'sub hy.1))).isClosed.measurableSet
        -- Apply Fubini along coordinate s!
        have hSimg_zero : volume (G '' CritG) = 0 := by
          let eqS := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 2) => ℝ) s
          have hmp := volume_preserving_piFinSuccAbove (fun _ : Fin (m + 2) => ℝ) s
          have hmp_symm := hmp.symm
          have hmeas_prod : MeasurableSet (eqS.symm ⁻¹' (G '' CritG)) :=
            eqS.symm.measurable hSimg_meas
          have hvol_eq : volume (G '' CritG) =
              (volume.prod volume) (eqS.symm ⁻¹' (G '' CritG)) := by
            rw [← hmp_symm.measure_preimage hSimg_meas.nullMeasurableSet]
            rfl
          rw [hvol_eq, Measure.prod_apply hmeas_prod]
          refine lintegral_eq_zero_iff (measurable_measure_prodMk_left hmeas_prod) |>.mpr ?_
          refine Filter.Eventually.of_forall fun t => ?_
          -- Show the t-slice is contained in critical values of G_t : Rn d → Rn (m + 1)
          let insL : Rn d →ₗ[ℝ] Rn (d + 1) :=
            { toFun := Fin.insertNth (α := fun _ => ℝ) r (0 : ℝ)
              map_add' := fun u₁ u₂ => by ext j; refine Fin.succAboveCases r ?_ ?_ j <;> simp
              map_smul' := fun c u => by ext j; refine Fin.succAboveCases r ?_ ?_ j <;> simp }
          let insC : Rn d →L[ℝ] Rn (d + 1) := insL.toContinuousLinearMap
          let remL : Rn (m + 2) →ₗ[ℝ] Rn (m + 1) :=
            { toFun := Fin.removeNth s
              map_add' := fun a b => by ext i; simp [Fin.removeNth]
              map_smul' := fun c a => by ext i; simp [Fin.removeNth] }
          let remC : Rn (m + 2) →L[ℝ] Rn (m + 1) := remL.toContinuousLinearMap
          let φ_t : Rn d → Rn (d + 1) := fun u => Fin.insertNth r t u
          have hφ_eq : φ_t = fun u => Pi.single r t + insC u := by
            ext u j
            refine Fin.succAboveCases r ?_ ?_ j
            · simp [φ_t, insC, insL]
            · intro i; simp [φ_t, insC, insL, Fin.succAbove_ne]
          have hφ_cd : ContDiff ℝ (d ^ 2 + 1 : ℕ) φ_t := by
            rw [hφ_eq]; exact contDiff_const.add insC.contDiff
          let U_t : Set (Rn d) := φ_t ⁻¹' V'
          have hU_t_open : IsOpen U_t := hV'open.preimage hφ_cd.continuous
          let G_t : Rn d → Rn (m + 1) := fun u => remC (G (φ_t u))
          have hG_t_cd : ContDiffOn ℝ (d ^ 2 + 1 : ℕ) G_t U_t :=
            remC.contDiff.comp_contDiffOn
              ((hG_cd.of_le (by exact_mod_cast (Nat.add_le_add_right (Nat.pow_le_pow_left (Nat.le_succ d) 2) 1))).comp
                hφ_cd.contDiffOn (fun _ hu => hu))
          have hih_t := ih (m + 1) (Nat.succ_pos m) U_t hU_t_open G_t hG_t_cd
          refine measure_mono_null ?_ hih_t
          intro z hz
          -- hz : eqS.symm (t, z) ∈ G '' CritG, i.e., Fin.insertNth s t z ∈ G '' CritG
          change eqS.symm (t, z) ∈ G '' CritG at hz
          obtain ⟨y, ⟨hyK', hyCrit⟩, hyG⟩ := hz
          have hyV' : y ∈ V' := hK'sub hyK'
          have hyr : y r = t := by
            have h1 := congr_fun hyG s
            rw [hG_coord y hyV'] at h1
            have h2 : eqS.symm (t, z) s = t := by
              simp [eqS, MeasurableEquiv.piFinSuccAbove_symm_apply]
            linarith
          let u : Rn d := Fin.removeNth r y
          have hφu : φ_t u = y := by
            simp only [φ_t, u, ← hyr]
            exact Fin.insertNth_self_removeNth r y
          have hu_mem : u ∈ U_t := by change φ_t u ∈ V'; rw [hφu]; exact hyV'
          have hGtu : G_t u = z := by
            simp only [G_t, hφu, hyG, remC, remL, LinearMap.coe_toContinuousLinearMap',
              LinearMap.coe_mk, AddHom.coe_mk]
            ext i
            simp [eqS, Fin.removeNth, MeasurableEquiv.piFinSuccAbove_symm_apply]
          have hdiffG : DifferentiableAt ℝ G y :=
            (hG_cd.contDiffAt (hV'open.mem_nhds hyV')).differentiableAt (by simp)
          have hnsurj_u : ¬ Function.Surjective (fderiv ℝ G_t u) := by
            intro hsurj
            apply hyCrit
            have hG_t_eq : G_t = fun v : Rn d => Fin.removeNth s (G (Fin.insertNth r (y r) v)) := by
              ext v i; simp [G_t, remC, remL, φ_t, hyr]
            rw [hG_t_eq] at hsurj
            exact surjective_of_slice_surjective hV'open hyV' hdiffG r s hG_coord hsurj
          exact ⟨u, ⟨hu_mem, hnsurj_u⟩, hGtu⟩
        refine ⟨V, hVopen, hx₀V, measure_mono_null ?_ hSimg_zero⟩
        rintro _ ⟨x, ⟨hxC0, hxV⟩, rfl⟩
        have hyK' : e x ∈ K' := Metric.ball_subset_closedBall hxV.2
        have hyV' : e x ∈ V' := hK'sub hyK'
        have hGex : G (e x) = F x := by simp [G, e.left_inv hxV.1]
        have hnsurj_G : ¬ Function.Surjective (fderiv ℝ G (e x)) := by
          intro hsurj
          apply hxC0.2.1
          have hdiff_F : DifferentiableAt ℝ F x :=
            (hF.contDiffAt (hU.mem_nhds hxC0.1)).differentiableAt (by simp)
          have hdiff_symm : DifferentiableAt ℝ e.symm (e x) :=
            (hsymm_cd.contDiffAt (hV'open.mem_nhds hyV')).differentiableAt (by simp)
          have hcomp : HasFDerivAt G ((fderiv ℝ F x).comp (fderiv ℝ e.symm (e x))) (e x) := by
            have h1 : HasFDerivAt F (fderiv ℝ F x) (e.symm (e x)) := by
              rw [e.left_inv hxV.1]; exact hdiff_F.hasFDerivAt
            have h2 := h1.comp (e x) hdiff_symm.hasFDerivAt
            exact h2
          rw [hcomp.fderiv] at hsurj
          exact Function.Surjective.of_comp hsurj
        exact ⟨e x, ⟨hyK', hnsurj_G⟩, hGex⟩
    refine measure_mono_null (Set.image_mono hsplit) ?_
    rw [Set.image_union, Set.image_union]
    refine measure_union_null (measure_union_null hvol_C0 ?_) hvol_flat
    rw [Set.image_iUnion₂]
    exact (measure_biUnion_null_iff (Finset.countable_toSet _)).mpr hvol_Ci

/-- **Milnor's Sard Theorem** transferred to `EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)`. -/
theorem sard_volume_zero_euclidean {d n : ℕ} (hn : 0 < n)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U)
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    (hF : ContDiffOn ℝ (d ^ 2 + 1 : ℕ) F U) :
    volume (F '' {x ∈ U | ¬ Function.Surjective (fderiv ℝ F x)}) = 0 := by
  let eD : EuclideanSpace ℝ (Fin d) ≃L[ℝ] Rn d :=
    PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)
  let eN : EuclideanSpace ℝ (Fin n) ≃L[ℝ] Rn n :=
    PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)
  let U' : Set (Rn d) := eD.symm ⁻¹' U
  have hU' : IsOpen U' := hU.preimage eD.symm.continuous
  let F' : Rn d → Rn n := fun y => eN (F (eD.symm y))
  have hF' : ContDiffOn ℝ (d ^ 2 + 1 : ℕ) F' U' :=
    eN.contDiff.comp_contDiffOn (hF.comp eD.symm.contDiff.contDiffOn (fun _ hy => hy))
  have hzero := sard_volume_zero d n hn U' hU' F' hF'
  obtain ⟨T, hST, hTm, hTv⟩ := exists_measurable_superset_of_null hzero
  have hsub : F '' {x ∈ U | ¬ Function.Surjective (fderiv ℝ F x)} ⊆ eN ⁻¹' T := by
    rintro _ ⟨x, ⟨hxU, hnsurj⟩, rfl⟩
    change eN (F x) ∈ T
    refine hST ⟨eD x, ⟨?_, ?_⟩, ?_⟩
    · change eD.symm (eD x) ∈ U
      simpa using hxU
    · intro hsurj
      apply hnsurj
      have hdiff : DifferentiableAt ℝ F x :=
        (hF.contDiffAt (hU.mem_nhds hxU)).differentiableAt (by simp)
      have hfd : HasFDerivAt F' ((eN : EuclideanSpace ℝ (Fin n) →L[ℝ] Rn n).comp
          ((fderiv ℝ F x).comp (eD.symm : Rn d →L[ℝ] EuclideanSpace ℝ (Fin d)))) (eD x) := by
        have h1 : HasFDerivAt (fun y => F (eD.symm y))
            ((fderiv ℝ F x).comp (eD.symm : Rn d →L[ℝ] EuclideanSpace ℝ (Fin d))) (eD x) := by
          have hFx : HasFDerivAt F (fderiv ℝ F x) (eD.symm (eD x)) := by
            simpa using hdiff.hasFDerivAt
          exact hFx.comp (eD x) eD.symm.hasFDerivAt
        exact eN.hasFDerivAt.comp (eD x) h1
      rw [hfd.fderiv] at hsurj
      intro z
      obtain ⟨v, hv⟩ := hsurj (eN z)
      exact ⟨eD.symm v, eN.injective hv⟩
    · simp [F']
  refine measure_mono_null hsub ?_
  have hpre_meas : MeasurableSet (eN ⁻¹' T) := eN.continuous.measurable hTm
  have hmp := (PiLp.volume_preserving_toLp (Fin n)).measure_preimage hpre_meas.nullMeasurableSet
  have hpre_eq : (WithLp.toLp 2) ⁻¹' (eN ⁻¹' T) = T := by
    ext y; rfl
  rw [hpre_eq] at hmp
  exact hmp.symm.trans hTv

/-! ### Module 2: Gaussian Convergence and Smoothness of Cross-Covariance -/

/-- Elementary 1D bound: `‖∫ t in 0..a, exp (I * t * m)‖ ≤ 2 / |m|` for `m ≠ 0`. -/
lemma norm_integral_exp_I_mul_le (a m : ℝ) (hm : m ≠ 0) :
    ‖∫ t in (0 : ℝ)..a, Complex.exp (Complex.I * (t : ℂ) * (m : ℂ))‖ ≤ 2 / |m| := by
  let c : ℂ := Complex.I * (m : ℂ)
  have hc : c ≠ 0 := mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hm)
  have hderiv : ∀ t : ℝ, HasDerivAt (fun s : ℝ => Complex.exp (c * (s : ℂ)) / c)
      (Complex.exp (Complex.I * (t : ℂ) * (m : ℂ))) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ => c * (s : ℂ)) c t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul c
    have h2 := (Complex.hasDerivAt_exp (c * (t : ℂ))).comp t h1
    have h3 : HasDerivAt (fun s : ℝ => Complex.exp (c * (s : ℂ)) / c)
        (Complex.exp (c * (t : ℂ)) * c / c) t := h2.div_const c
    have heq : Complex.exp (c * (t : ℂ)) * c / c = Complex.exp (Complex.I * (t : ℂ) * (m : ℂ)) := by
      rw [mul_div_cancel_right₀ _ hc]; congr 1; simp [c]; ring
    rwa [heq] at h3
  have hint : IntervalIntegrable (fun t : ℝ => Complex.exp (Complex.I * (t : ℂ) * (m : ℂ))) volume 0 a :=
    (Continuous.intervalIntegrable (by fun_prop) 0 a)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hderiv t) hint]
  have hnorm_c : ‖c‖ = |m| := by
    simp [c, Complex.norm_I, Complex.norm_real]
  rw [← sub_div, norm_div, hnorm_c]
  refine div_le_div_of_nonneg_right ?_ (abs_nonneg m)
  have h1 : ‖Complex.exp (c * (a : ℂ))‖ = 1 := by
    have : c * (a : ℂ) = ((m * a : ℝ) : ℂ) * Complex.I := by simp [c]; ring
    rw [this, Complex.norm_exp_ofReal_mul_I]
  have h2 : ‖Complex.exp (c * (0 : ℂ))‖ = 1 := by simp
  calc ‖Complex.exp (c * (a : ℂ)) - Complex.exp (c * (0 : ℂ))‖
      ≤ ‖Complex.exp (c * (a : ℂ))‖ + ‖Complex.exp (c * (0 : ℂ))‖ := norm_sub_le _ _
    _ = 2 := by rw [h1, h2]; norm_num

/-- If `e^{I * t * m_k} → g t` for all `t ∈ [0, δ]` where `g` is continuous and `g 0 = 1`,
then `m_k` converges to some real number `m₀` with `g t = e^{I * t * m₀}` on `[0, δ]`. -/
lemma exists_tendsto_of_tendsto_exp_I_mul {m : ℕ → ℝ} {g : ℝ → ℂ} {δ : ℝ} (hδ : 0 < δ)
    (hg_cont : ContinuousOn g (Set.Icc 0 δ)) (hg0 : g 0 = 1)
    (htend : ∀ t ∈ Set.Icc 0 δ,
      Tendsto (fun k => Complex.exp (Complex.I * (t : ℂ) * (m k : ℂ))) atTop (𝓝 (g t))) :
    ∃ m₀ : ℝ, Tendsto m atTop (𝓝 m₀) := by
  -- Step 1: pick a ∈ (0, δ] such that ∫ t in 0..a, g t ≠ 0 (since g 0 = 1 and g is continuous)
  have hre : ∃ a ∈ Set.Ioc (0 : ℝ) δ, ∀ t ∈ Set.Icc (0 : ℝ) a, (1 / 2 : ℝ) ≤ (g t).re := by
    have hcont_at : ContinuousWithinAt (fun t => (g t).re) (Set.Icc 0 δ) 0 :=
      (Complex.continuous_re.comp_continuousOn hg_cont).continuousWithinAt ⟨le_rfl, hδ.le⟩
    rw [Metric.continuousWithinAt_iff] at hcont_at
    obtain ⟨r, hr, hball⟩ := hcont_at (1 / 2) (by norm_num)
    let a := min δ (r / 2)
    have ha0 : 0 < a := lt_min hδ (by linarith)
    have haδ : a ≤ δ := min_le_left _ _
    refine ⟨a, ⟨ha0, haδ⟩, fun t ht => ?_⟩
    have htI : t ∈ Set.Icc 0 δ := ⟨ht.1, ht.2.trans haδ⟩
    have hdist : dist t 0 < r := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
      exact lt_of_le_of_lt (ht.2.trans (min_le_right _ _)) (by linarith)
    have h1 := hball htI hdist
    rw [hg0, Complex.one_re, Real.dist_eq] at h1
    linarith [(abs_lt.mp h1).1]
  obtain ⟨a, ⟨ha0, haδ⟩, hgre⟩ := hre
  -- Compute lower bound on ‖∫ t in 0..a, g t‖
  have hint_g : IntervalIntegrable g volume 0 a :=
    (hg_cont.mono (Set.Icc_subset_Icc_right haδ)).intervalIntegrable_of_Icc ha0.le
  have hre_int : a / 2 ≤ (∫ t in (0 : ℝ)..a, g t).re := by
    have h1 : (∫ t in (0 : ℝ)..a, g t).re = ∫ t in (0 : ℝ)..a, (g t).re := by
      change Complex.reCLM (∫ t in (0 : ℝ)..a, g t) = _
      rw [← Complex.reCLM.intervalIntegral_comp_comm hint_g]
      rfl
    rw [h1]
    have h2 : ∫ _ in (0 : ℝ)..a, (1 / 2 : ℝ) ≤ ∫ t in (0 : ℝ)..a, (g t).re := by
      refine intervalIntegral.integral_mono_on ha0.le intervalIntegrable_const ?_ hgre
      exact (Complex.continuous_re.comp_continuousOn
        (hg_cont.mono (Set.Icc_subset_Icc_right haδ))).intervalIntegrable_of_Icc ha0.le
    simpa [intervalIntegral.integral_const, smul_eq_mul, mul_comm, div_eq_mul_inv] using h2
  have hnorm_g : a / 2 ≤ ‖∫ t in (0 : ℝ)..a, g t‖ :=
    hre_int.trans (Complex.re_le_norm _)
  -- By DCT, ∫ t in 0..a, exp(I*t*m k) → ∫ t in 0..a, g t
  have hint_tend : Tendsto (fun k => ∫ t in (0 : ℝ)..a, Complex.exp (Complex.I * (t : ℂ) * (m k : ℂ)))
      atTop (𝓝 (∫ t in (0 : ℝ)..a, g t)) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => (1 : ℝ)) ?_ ?_ ?_ ?_
    · exact Eventually.of_forall fun k => (by fun_prop : Continuous _).aestronglyMeasurable
    · exact Eventually.of_forall fun k => ae_of_all _ fun t _ => by
        have : Complex.I * (t : ℂ) * (m k : ℂ) = ((t * m k : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [this, Complex.norm_exp_ofReal_mul_I]
    · exact intervalIntegrable_const
    · refine ae_of_all _ fun t ht => ?_
      rw [Set.uIoc_of_le ha0.le] at ht
      exact htend t ⟨ht.1.le, ht.2.trans haδ⟩
  -- Hence |m k| is eventually bounded by 8 / a
  have hbdd : ∃ R : ℝ, ∀ k, |m k| ≤ R := by
    have hev : ∀ᶠ k in atTop, a / 4 ≤ ‖∫ t in (0 : ℝ)..a, Complex.exp (Complex.I * (t : ℂ) * (m k : ℂ))‖ := by
      have hnt := hint_tend.norm
      exact (hnt.eventually (Ici_mem_nhds (lt_of_lt_of_le (by linarith) hnorm_g)))
    obtain ⟨K, hK⟩ := eventually_atTop.mp hev
    have htail : ∀ k ≥ K, |m k| ≤ 8 / a := by
      intro k hk
      by_cases hmk : m k = 0
      · rw [hmk, abs_zero]; positivity
      · have h1 := hK k hk
        have h2 := norm_integral_exp_I_mul_le a (m k) hmk
        have h3 : a / 4 ≤ 2 / |m k| := h1.trans h2
        have habs_pos : 0 < |m k| := abs_pos.mpr hmk
        rw [le_div_iff₀ habs_pos] at h3
        rw [le_div_iff₀ ha0]
        linarith
    refine ⟨max (8 / a) (∑ j ∈ Finset.range K, |m j|), fun k => ?_⟩
    by_cases hk : k < K
    · exact (Finset.single_le_sum (fun j _ => abs_nonneg (m j)) (Finset.mem_range.mpr hk)).trans
        (le_max_right _ _)
    · exact (htail k (Nat.not_lt.mp hk)).trans (le_max_left _ _)
  -- Compactness: m takes values in [-R, R], and any two cluster points must be equal!
  obtain ⟨R, hR⟩ := hbdd
  have hcomp : IsCompact (Set.Icc (-R) R) := isCompact_Icc
  obtain ⟨m₀, _, φ, hφ_mono, hφ_tend⟩ :=
    hcomp.tendsto_subseq (fun k => ⟨neg_le_of_abs_le (hR k), le_of_abs_le (hR k)⟩)
  refine ⟨m₀, ?_⟩
  -- If m did not converge to m₀, extract a second subsequence converging to m₁ ≠ m₀
  by_contra hnot
  rw [Metric.tendsto_atTop] at hnot
  push Not at hnot
  obtain ⟨ε, hε, hinf⟩ := hnot
  -- Build strictly increasing ψ with |m (ψ k) - m₀| ≥ ε
  have hex_next : ∀ N : ℕ, ∃ k ≥ N, ε ≤ dist (m k) m₀ := hinf
  choose next hnext_ge hnext_dist using hex_next
  let ψ : ℕ → ℕ := Nat.rec (next 0) (fun _ prev => next (prev + 1))
  have hψ_strict : StrictMono ψ := strictMono_nat_of_lt_succ fun k => by
    have : ψ (k + 1) = next (ψ k + 1) := rfl
    rw [this]; exact Nat.lt_of_succ_le (hnext_ge (ψ k + 1))
  have hψ_dist : ∀ k, ε ≤ dist (m (ψ k)) m₀ := by
    intro k; cases k with
    | zero => exact hnext_dist 0
    | succ k => exact hnext_dist (ψ k + 1)
  obtain ⟨m₁, _, χ, hχ_mono, hχ_tend⟩ :=
    hcomp.tendsto_subseq (fun k => ⟨neg_le_of_abs_le (hR (ψ k)), le_of_abs_le (hR (ψ k))⟩)
  have hm₁_ne : m₁ ≠ m₀ := by
    intro heq
    have h1 := hχ_tend.dist (tendsto_const_nhds (x := m₀))
    rw [heq, dist_self] at h1
    have h2 : ε ≤ 0 := ge_of_tendsto h1 (Eventually.of_forall fun k => hψ_dist (χ k))
    linarith
  -- Both m₀ and m₁ satisfy exp(I * t * m₀) = g t = exp(I * t * m₁) for all t ∈ [0, δ]
  have heq_exp : ∀ t ∈ Set.Icc (0 : ℝ) δ,
      Complex.exp (Complex.I * (t : ℂ) * (m₀ : ℂ)) = Complex.exp (Complex.I * (t : ℂ) * (m₁ : ℂ)) := by
    intro t ht
    have h0 : Tendsto (fun k => Complex.exp (Complex.I * (t : ℂ) * (m (φ k) : ℂ)))
        atTop (𝓝 (Complex.exp (Complex.I * (t : ℂ) * (m₀ : ℂ)))) :=
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).continuousAt.tendsto.comp hφ_tend
    have h1 : Tendsto (fun k => Complex.exp (Complex.I * (t : ℂ) * (m (ψ (χ k)) : ℂ)))
        atTop (𝓝 (Complex.exp (Complex.I * (t : ℂ) * (m₁ : ℂ)))) :=
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).continuousAt.tendsto.comp hχ_tend
    have hg0' := (htend t ht).comp hφ_mono.tendsto_atTop
    have hg1' := (htend t ht).comp (hψ_strict.comp hχ_mono).tendsto_atTop
    exact (tendsto_nhds_unique h0 hg0').trans (tendsto_nhds_unique hg1' h1)
  -- Pick t ∈ (0, δ] with 0 < t * |m₀ - m₁| < 2 * π: impossible since exp(I * t * (m₀ - m₁)) = 1
  let d := |m₀ - m₁|
  have hd : 0 < d := abs_pos.mpr (sub_ne_zero.mpr hm₁_ne.symm)
  let t := min δ (Real.pi / d)
  have ht0 : 0 < t := lt_min hδ (div_pos Real.pi_pos hd)
  have htI : t ∈ Set.Icc 0 δ := ⟨ht0.le, min_le_left _ _⟩
  have h1 := heq_exp t htI
  rw [Complex.exp_eq_exp_iff_exists_int] at h1
  obtain ⟨k, hk⟩ := h1
  have hre_k : t * (m₀ - m₁) = (k : ℝ) * (2 * Real.pi) := by
    have h2 := congr_arg Complex.im hk
    simp only [Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.intCast_re, Complex.intCast_im,
      Complex.re_ofNat, Complex.im_ofNat,
      zero_mul, mul_zero, one_mul, mul_one, add_zero, zero_add, sub_zero] at h2
    linarith
  have habs_k : |(k : ℝ)| * (2 * Real.pi) = t * d := by
    have := congr_arg abs hre_k
    rw [abs_mul, abs_of_pos ht0, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)] at this
    exact this.symm
  have htd_pos : 0 < t * d := mul_pos ht0 hd
  have htd_le : t * d ≤ Real.pi := by
    calc t * d ≤ (Real.pi / d) * d := mul_le_mul_of_nonneg_right (min_le_right _ _) hd.le
      _ = Real.pi := div_mul_cancel₀ _ hd.ne'
  have hk_ne : k ≠ 0 := by
    intro hk0; rw [hk0, Int.cast_zero, abs_zero, zero_mul] at habs_k; linarith
  have hk_ge1 : (1 : ℝ) ≤ |(k : ℝ)| := by
    exact_mod_cast Int.one_le_abs hk_ne
  have hge2pi : 2 * Real.pi ≤ |(k : ℝ)| * (2 * Real.pi) := by
    nlinarith [Real.pi_pos]
  linarith [Real.pi_pos, habs_k, htd_le, hge2pi]

/-- 1D real Gaussian convergence: if `X_k` are Gaussian and `X_k → X` a.e., then `X` is Gaussian,
and both means and variances converge. -/
lemma hasGaussianLaw_real_of_tendsto_ae {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ} {X₀ : Ω → ℝ}
    (hX : ∀ k, HasGaussianLaw (X k) μ) (hX₀_meas : AEMeasurable X₀ μ)
    (htend : ∀ᵐ s ∂μ, Tendsto (fun k => X k s) atTop (𝓝 (X₀ s))) :
    HasGaussianLaw X₀ μ ∧
      Tendsto (fun k => ∫ s, X k s ∂μ) atTop (𝓝 (∫ s, X₀ s ∂μ)) ∧
      Tendsto (fun k => Var[X k; μ]) atTop (𝓝 Var[X₀; μ]) := by
  -- CharFun converges pointwise by DCT
  have hcf_tend : ∀ t : ℝ, Tendsto (fun k => charFun (μ.map (X k)) t)
      atTop (𝓝 (charFun (μ.map X₀) t)) := by
    intro t
    have hmap : ∀ k, charFun (μ.map (X k)) t = ∫ s, Complex.exp ((t * X k s : ℝ) * Complex.I) ∂μ := by
      intro k
      rw [charFun_apply_real, integral_map (hX k).aemeasurable (by fun_prop)]
      congr 1; ext s; push_cast; rfl
    have hmap₀ : charFun (μ.map X₀) t = ∫ s, Complex.exp ((t * X₀ s : ℝ) * Complex.I) ∂μ := by
      rw [charFun_apply_real, integral_map hX₀_meas (by fun_prop)]
      congr 1; ext s; push_cast; rfl
    simp_rw [hmap, hmap₀]
    refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ)) ?_ (integrable_const 1) ?_ ?_
    · intro k
      exact ((Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).mul continuous_const)).measurable.comp_aemeasurable
        (hX k).aemeasurable).aestronglyMeasurable
    · intro k
      exact ae_of_all _ fun s => by rw [Complex.norm_exp_ofReal_mul_I]
    · filter_upwards [htend] with s hs
      exact (Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).mul continuous_const)).continuousAt.tendsto.comp hs
  -- Explicit formula for charFun (μ.map (X k)) t
  have hcf_eq : ∀ k (t : ℝ), charFun (μ.map (X k)) t =
      Complex.exp (((t * ∫ s, X k s ∂μ : ℝ) : ℂ) * Complex.I -
        ((t ^ 2 * Var[X k; μ] / 2 : ℝ) : ℂ)) := by
    intro k t
    have h1 := (hX k).charFun_map_eq t
    rw [h1]
    congr 1
    have hint : (∫ s, ⟪t, X k s⟫ ∂μ) = t * ∫ s, X k s ∂μ := by
      simp only [RCLike.inner_apply, conj_trivial]
      simp_rw [mul_comm (X k _) t]
      exact integral_const_mul t (X k)
    have hvar : Var[fun s => ⟪t, X k s⟫; μ] = t ^ 2 * Var[X k; μ] := by
      simp only [RCLike.inner_apply, conj_trivial]
      simp_rw [mul_comm (X k _) t]
      exact variance_const_mul t (X k) μ
    rw [hint, hvar]
    push_cast
    ring
  have hnorm_eq : ∀ k (t : ℝ), ‖charFun (μ.map (X k)) t‖ = Real.exp (-(t ^ 2 * Var[X k; μ] / 2)) := by
    intro k t
    rw [hcf_eq k t, Complex.norm_exp]
    have hre : (((t * ∫ s, X k s ∂μ : ℝ) : ℂ) * Complex.I - ((t ^ 2 * Var[X k; μ] / 2 : ℝ) : ℂ)).re =
        -(t ^ 2 * Var[X k; μ] / 2) := by
      simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_self, zero_sub]
    rw [hre]
  -- Continuity of charFun (μ.map X₀) at 0 with value 1
  have : IsProbabilityMeasure (μ.map X₀) := Measure.isProbabilityMeasure_map hX₀_meas
  have hcf0_cont : Continuous (charFun (μ.map X₀)) := continuous_charFun
  have hcf0_zero : charFun (μ.map X₀) 0 = 1 := by simp [charFun_zero]
  -- Pick δ > 0 so ‖charFun (μ.map X₀) t‖ ≥ 1/2 on [0, δ]
  have hδ_ex : ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Set.Icc 0 δ, (1 / 2 : ℝ) ≤ ‖charFun (μ.map X₀) t‖ := by
    have hcont := hcf0_cont.norm.continuousAt (x := 0)
    rw [Metric.continuousAt_iff] at hcont
    obtain ⟨δ, hδ, hball⟩ := hcont (1 / 2) (by norm_num)
    refine ⟨δ / 2, by linarith, fun t ht => ?_⟩
    have h1 := hball (by rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]; linarith [ht.2])
    rw [hcf0_zero, norm_one, Real.dist_eq] at h1
    linarith [(abs_lt.mp h1).1]
  obtain ⟨δ, hδ, hcf0_pos⟩ := hδ_ex
  -- Variance converges!
  let v₀ : ℝ := -(2 / δ ^ 2) * Real.log ‖charFun (μ.map X₀) δ‖
  have hv_tend : Tendsto (fun k => Var[X k; μ]) atTop (𝓝 v₀) := by
    have hnt := (hcf_tend δ).norm
    simp_rw [hnorm_eq] at hnt
    have hpos : 0 < ‖charFun (μ.map X₀) δ‖ := lt_of_lt_of_le (by norm_num) (hcf0_pos δ ⟨hδ.le, le_rfl⟩)
    have hlog := (Real.continuousAt_log hpos.ne').tendsto.comp hnt
    have hsimp : (fun k => -(2 / δ ^ 2) * Real.log (Real.exp (-(δ ^ 2 * Var[X k; μ] / 2)))) =
        fun k => Var[X k; μ] := by
      ext k; rw [Real.log_exp]; field_simp [hδ.ne']
    rw [← hsimp]
    exact hlog.const_mul (-(2 / δ ^ 2))
  have hv₀_nonneg : 0 ≤ v₀ := ge_of_tendsto hv_tend (Eventually.of_forall fun k => variance_nonneg _ _)
  -- Mean converges using exists_tendsto_of_tendsto_exp_I_mul!
  let g : ℝ → ℂ := fun t => charFun (μ.map X₀) t * Complex.exp ((t ^ 2 * v₀ / 2 : ℝ) : ℂ)
  have hg_cont : ContinuousOn g (Set.Icc 0 δ) :=
    (hcf0_cont.mul (Complex.continuous_exp.comp (Complex.continuous_ofReal.comp (by fun_prop)))).continuousOn
  have hg0 : g 0 = 1 := by simp [g, hcf0_zero]
  have hexp_tend : ∀ t ∈ Set.Icc 0 δ,
      Tendsto (fun k => Complex.exp (Complex.I * (t : ℂ) * ((∫ s, X k s ∂μ : ℝ) : ℂ)))
        atTop (𝓝 (g t)) := by
    intro t _
    have h1 : ∀ k, Complex.exp (Complex.I * (t : ℂ) * ((∫ s, X k s ∂μ : ℝ) : ℂ)) =
        charFun (μ.map (X k)) t * Complex.exp ((t ^ 2 * Var[X k; μ] / 2 : ℝ) : ℂ) := by
      intro k
      rw [hcf_eq k t, ← Complex.exp_add]
      congr 1; push_cast; ring
    simp_rw [h1]
    refine (hcf_tend t).mul ?_
    refine (Complex.continuous_exp.comp Complex.continuous_ofReal).continuousAt.tendsto.comp ?_
    exact ((hv_tend.const_mul (t ^ 2)).div_const 2)
  obtain ⟨m₀, hm_tend⟩ := exists_tendsto_of_tendsto_exp_I_mul hδ hg_cont hg0 hexp_tend
  -- Therefore charFun (μ.map X₀) t = exp (t * m₀ * I - t^2 * v₀ / 2) for ALL t : ℝ!
  have hcf₀_formula : ∀ t : ℝ, charFun (μ.map X₀) t =
      Complex.exp (((t * m₀ : ℝ) : ℂ) * Complex.I - ((t ^ 2 * v₀ / 2 : ℝ) : ℂ)) := by
    intro t
    have hlim : Tendsto (fun k => charFun (μ.map (X k)) t) atTop
        (𝓝 (Complex.exp (((t * m₀ : ℝ) : ℂ) * Complex.I - ((t ^ 2 * v₀ / 2 : ℝ) : ℂ)))) := by
      simp_rw [hcf_eq]
      refine Complex.continuous_exp.continuousAt.tendsto.comp ?_
      refine Tendsto.sub ?_ ?_
      · exact ((Complex.continuous_ofReal.continuousAt.tendsto.comp (hm_tend.const_mul t)).mul_const _)
      · exact Complex.continuous_ofReal.continuousAt.tendsto.comp ((hv_tend.const_mul (t ^ 2)).div_const 2)
    exact tendsto_nhds_unique (hcf_tend t) hlim
  -- Identify μ.map X₀ as IsGaussian with mean m₀ and variance v₀!
  let f : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := v₀ • (ContinuousLinearMap.mul ℝ ℝ)
  have hf_psd : f.toBilinForm.IsPosSemidef := by
    refine ⟨⟨fun x y => by change v₀ * (x * y) = v₀ * (y * x); ring⟩, ⟨fun x => ?_⟩⟩
    change 0 ≤ v₀ * (x * x)
    exact mul_nonneg hv₀_nonneg (mul_self_nonneg x)
  have hcf₀_form' : ∀ t : ℝ, charFun (μ.map X₀) t =
      Complex.exp (⟪t, m₀⟫ * Complex.I - f t t / 2) := by
    intro t
    rw [hcf₀_formula t]
    congr 1
    simp only [RCLike.inner_apply, conj_trivial, f, smul_apply,
      ContinuousLinearMap.mul_apply', smul_eq_mul]
    push_cast; ring
  have hisG : IsGaussian (μ.map X₀) :=
    isGaussian_iff_gaussian_charFun.mpr ⟨m₀, f, hf_psd, hcf₀_form'⟩
  have hcongr := gaussian_charFun_congr m₀ f hf_psd hcf₀_form'
  have hm₀_eq : m₀ = ∫ s, X₀ s ∂μ := by
    rw [hcongr.1]
    exact integral_map hX₀_meas aestronglyMeasurable_id
  have hv₀_eq : v₀ = Var[X₀; μ] := by
    have h1 := congr_arg (fun B : ℝ →L[ℝ] ℝ →L[ℝ] ℝ => B 1 1) hcongr.2
    simp only [f, smul_apply, ContinuousLinearMap.mul_apply', smul_eq_mul,
      mul_one, covarianceBilin_real, one_mul] at h1
    rw [h1, variance_map aemeasurable_id hX₀_meas]
    rfl
  exact ⟨⟨hisG⟩, hm₀_eq ▸ hm_tend, hv₀_eq ▸ hv_tend⟩

/-- Congruence helper for `HasGaussianLaw` avoiding function-equality boilerplate. -/
lemma hasGaussianLaw_congr {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure Ω}
    {X Y : Ω → E} (hX : HasGaussianLaw X μ) (h : ∀ s, X s = Y s) : HasGaussianLaw Y μ := by
  have heq : X = Y := funext h
  exact heq ▸ hX

/-- Covariance converges under a.e. convergence of jointly Gaussian real random variables. -/
lemma tendsto_cov_of_tendsto_ae {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X Y : ℕ → Ω → ℝ} {X₀ Y₀ : Ω → ℝ}
    (hX : ∀ k, HasGaussianLaw (X k) μ) (hY : ∀ k, HasGaussianLaw (Y k) μ)
    (hXY : ∀ k, HasGaussianLaw (fun s => X k s + Y k s) μ)
    (hX₀_meas : AEMeasurable X₀ μ) (hY₀_meas : AEMeasurable Y₀ μ)
    (htendX : ∀ᵐ s ∂μ, Tendsto (fun k => X k s) atTop (𝓝 (X₀ s)))
    (htendY : ∀ᵐ s ∂μ, Tendsto (fun k => Y k s) atTop (𝓝 (Y₀ s))) :
    Tendsto (fun k => cov[X k, Y k; μ]) atTop (𝓝 cov[X₀, Y₀; μ]) := by
  have h1 := hasGaussianLaw_real_of_tendsto_ae hX hX₀_meas htendX
  have h2 := hasGaussianLaw_real_of_tendsto_ae hY hY₀_meas htendY
  have h3 := hasGaussianLaw_real_of_tendsto_ae hXY (hX₀_meas.add hY₀_meas)
    (by filter_upwards [htendX, htendY] with s hsX hsY; exact hsX.add hsY)
  have hpol : ∀ {A B : Ω → ℝ}, MemLp A 2 μ → MemLp B 2 μ →
      cov[A, B; μ] = (Var[fun s => A s + B s; μ] - Var[A; μ] - Var[B; μ]) / 2 := by
    intro A B hA hB
    have hv := variance_add hA hB
    change Var[fun s => A s + B s; μ] = Var[A; μ] + 2 * cov[A, B; μ] + Var[B; μ] at hv
    linarith
  have hpol_k : ∀ k, cov[X k, Y k; μ] =
      (Var[fun s => X k s + Y k s; μ] - Var[X k; μ] - Var[Y k; μ]) / 2 := fun k =>
    hpol (hX k).memLp_two (hY k).memLp_two
  have hpol_0 : cov[X₀, Y₀; μ] =
      (Var[fun s => X₀ s + Y₀ s; μ] - Var[X₀; μ] - Var[Y₀; μ]) / 2 :=
    hpol h1.1.memLp_two h2.1.memLp_two
  simp_rw [hpol_k, hpol_0]
  exact ((h3.2.2.sub h1.2.2).sub h2.2.2).div_const 2

/-- Any pointwise a.e. limit of real Gaussian processes is a Gaussian process. -/
lemma isGaussianProcess_of_tendsto_ae {T Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : ℕ → T → Ω → ℝ} {X₀ : T → Ω → ℝ}
    (hX : ∀ k, IsGaussianProcess (X k) μ)
    (hX₀_meas : ∀ t, AEMeasurable (X₀ t) μ)
    (htend : ∀ t, ∀ᵐ s ∂μ, Tendsto (fun k => X k t s) atTop (𝓝 (X₀ t s))) :
    IsGaussianProcess X₀ μ where
  hasGaussianLaw I := by
    let e : (I → ℝ) ≃L[ℝ] EuclideanSpace ℝ I :=
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : I => ℝ)).symm
    let W : ℕ → Ω → EuclideanSpace ℝ I := fun k s => e (fun t : I => X k t.1 s)
    let W₀ : Ω → EuclideanSpace ℝ I := fun s => e (fun t : I => X₀ t.1 s)
    have hWk : ∀ k, HasGaussianLaw (W k) μ := fun k => ((hX k).hasGaussianLaw I).map_equiv_fun e
    have hW₀_meas : AEMeasurable W₀ μ :=
      e.continuous.measurable.comp_aemeasurable (aemeasurable_pi_lambda _ (fun t => hX₀_meas t.1))
    have hW_tend : ∀ᵐ s ∂μ, Tendsto (fun k => W k s) atTop (𝓝 (W₀ s)) := by
      have hall : ∀ᵐ s ∂μ, ∀ t : I, Tendsto (fun k => X k t.1 s) atTop (𝓝 (X₀ t.1 s)) :=
        ae_all_iff.mpr (fun t => htend t.1)
      filter_upwards [hall] with s hs
      exact e.continuous.continuousAt.tendsto.comp (tendsto_pi_nhds.mpr hs)
    have hW₀_G : HasGaussianLaw W₀ μ := by
      rw [hasGaussianLaw_iff_charFun_map_eq hW₀_meas]
      intro ξ
      -- charFun (μ.map (W k)) ξ → charFun (μ.map W₀) ξ by DCT
      have hcf_tend : Tendsto (fun k => charFun (μ.map (W k)) ξ) atTop (𝓝 (charFun (μ.map W₀) ξ)) := by
        have hmap : ∀ k, charFun (μ.map (W k)) ξ =
            ∫ s, Complex.exp ((⟪ξ, W k s⟫ : ℝ) * Complex.I) ∂μ := by
          intro k
          rw [charFun_apply, integral_map (hWk k).aemeasurable (by fun_prop)]
          congr 1; ext s; rw [real_inner_comm]
        have hmap₀ : charFun (μ.map W₀) ξ =
            ∫ s, Complex.exp ((⟪ξ, W₀ s⟫ : ℝ) * Complex.I) ∂μ := by
          rw [charFun_apply, integral_map hW₀_meas (by fun_prop)]
          congr 1; ext s; rw [real_inner_comm]
        simp_rw [hmap, hmap₀]
        refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ)) ?_ (integrable_const 1) ?_ ?_
        · intro k
          exact ((Complex.continuous_exp.comp
            ((Complex.continuous_ofReal.comp (continuous_const.inner continuous_id)).mul continuous_const)).measurable.comp_aemeasurable
            (hWk k).aemeasurable).aestronglyMeasurable
        · intro k
          exact ae_of_all _ fun s => by rw [Complex.norm_exp_ofReal_mul_I]
        · filter_upwards [hW_tend] with s hs
          exact (Complex.continuous_exp.comp
            ((Complex.continuous_ofReal.comp (continuous_const.inner continuous_id)).mul continuous_const)).continuousAt.tendsto.comp hs
      -- 1D projection L_ξ k s = ⟪ξ, W k s⟫ converges a.e. to ⟪ξ, W₀ s⟫
      let L : EuclideanSpace ℝ I →L[ℝ] ℝ := innerSL ℝ ξ
      have h1d := hasGaussianLaw_real_of_tendsto_ae (X := fun k s => ⟪ξ, W k s⟫)
        (X₀ := fun s => ⟪ξ, W₀ s⟫)
        (fun k => (hWk k).map_fun L)
        (L.continuous.measurable.comp_aemeasurable hW₀_meas)
        (by filter_upwards [hW_tend] with s hs; exact L.continuous.continuousAt.tendsto.comp hs)
      have hlim : Tendsto (fun k => charFun (μ.map (W k)) ξ) atTop
          (𝓝 (Complex.exp (((∫ s, ⟪ξ, W₀ s⟫ ∂μ : ℝ) : ℂ) * Complex.I -
            ((Var[fun s => ⟪ξ, W₀ s⟫; μ] : ℝ) : ℂ) / 2))) := by
        simp_rw [fun k => (hWk k).charFun_map_eq ξ]
        refine Complex.continuous_exp.continuousAt.tendsto.comp ?_
        refine Tendsto.sub ?_ ?_
        · exact (Complex.continuous_ofReal.continuousAt.tendsto.comp h1d.2.1).mul_const _
        · exact (Complex.continuous_ofReal.continuousAt.tendsto.comp h1d.2.2).div_const 2
      exact tendsto_nhds_unique hcf_tend hlim
    have hback := hW₀_G.map_equiv_fun e.symm
    have heq : (fun s => e.symm (W₀ s)) = fun s (t : I) => X₀ t.1 s := by
      ext s t; simp [W₀]
    rwa [heq] at hback

/-- Continuous partial derivatives along the standard Euclidean basis imply Fréchet differentiability. -/
lemma hasFDerivAt_of_continuous_partials {N : ℕ} {g : EuclideanSpace ℝ (Fin N) → ℝ}
    {dg : Fin N → EuclideanSpace ℝ (Fin N) → ℝ}
    (hcont : ∀ r, Continuous (dg r))
    (hpart : ∀ (r : Fin N) (y : EuclideanSpace ℝ (Fin N)),
      HasDerivAt (fun t : ℝ => g (y + t • WithLp.toLp 2 (Pi.single r 1))) (dg r y) 0)
    (x : EuclideanSpace ℝ (Fin N)) :
    HasFDerivAt g
      (∑ r : Fin N, (dg r x) •
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => ℝ) r).comp
          (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin N => ℝ) :
            EuclideanSpace ℝ (Fin N) →L[ℝ] (Fin N → ℝ)))) x := by
  let e : Fin N → EuclideanSpace ℝ (Fin N) := fun r => WithLp.toLp 2 (Pi.single r (1 : ℝ))
  let L : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ :=
    ∑ r : Fin N, (dg r x) •
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => ℝ) r).comp
        (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin N => ℝ) :
          EuclideanSpace ℝ (Fin N) →L[ℝ] (Fin N → ℝ)))
  have hL_apply : ∀ h : EuclideanSpace ℝ (Fin N), L h = ∑ r : Fin N, dg r x * h.ofLp r := by
    intro h
    simp [L, smul_eq_mul]
  -- Derivative along line y + t • e r at ANY t : ℝ
  have hpart_t : ∀ (r : Fin N) (y : EuclideanSpace ℝ (Fin N)) (t : ℝ),
      HasDerivAt (fun s : ℝ => g (y + s • e r)) (dg r (y + t • e r)) t := by
    intro r y t
    have hsub : HasDerivAt (fun s : ℝ => s - t) 1 t := (hasDerivAt_id t).sub_const t
    have h0 : HasDerivAt (fun s : ℝ => g ((y + t • e r) + s • e r)) (dg r (y + t • e r)) (t - t) := by
      rw [sub_self]; exact hpart r (y + t • e r)
    have hshift := HasDerivAt.comp t (h₂ := fun s => g ((y + t • e r) + s • e r))
      (h := fun s => s - t) h0 hsub
    have heq : (fun s : ℝ => g ((y + t • e r) + (s - t) • e r)) = fun s : ℝ => g (y + s • e r) := by
      ext s; congr 1; rw [sub_smul]; abel
    have h1 : HasDerivAt (fun s : ℝ => g (y + s • e r)) (dg r (y + t • e r) * 1) t := by
      simpa [Function.comp_def, heq] using hshift
    simpa using h1
  -- Telescoping points p h k = x + ∑ j < k, h j • e j
  let p : EuclideanSpace ℝ (Fin N) → ℕ → EuclideanSpace ℝ (Fin N) :=
    fun h k => x + ∑ r : Fin N, if r.1 < k then h.ofLp r • e r else 0
  have hp0 : ∀ h, p h 0 = x := by
    intro h; simp [p]
  have hpN : ∀ h, p h N = x + h := by
    intro h
    simp only [p]
    congr 1
    ext i
    simp only [Fin.is_lt, ↓reduceIte, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul,
      Pi.smul_apply, smul_eq_mul, e, Pi.single_apply]
    simp
  have hp_succ : ∀ h (k : ℕ) (hk : k < N),
      p h (k + 1) = p h k + h.ofLp ⟨k, hk⟩ • e ⟨k, hk⟩ := by
    intro h k hk
    simp only [p, add_assoc]
    congr 1
    ext i
    simp only [WithLp.ofLp_add, Pi.add_apply, WithLp.ofLp_sum, Finset.sum_apply,
      WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, e, Pi.single_apply]
    have hsplit : ∀ r : Fin N,
        (if r.1 < k + 1 then (h.ofLp r • e r).ofLp i else (0 : ℝ)) =
        (if r.1 < k then (h.ofLp r • e r).ofLp i else 0) +
        (if r = ⟨k, hk⟩ then (h.ofLp r • e r).ofLp i else 0) := by
      intro r
      by_cases hlt : r.1 < k
      · have hne : r ≠ ⟨k, hk⟩ := fun heq => by simp [heq] at hlt
        have hlt1 : r.1 < k + 1 := by omega
        simp [hlt, hlt1, hne]
      · by_cases heq : r = ⟨k, hk⟩
        · subst heq; simp
        · have hne : r.1 ≠ k := fun h' => heq (Fin.ext h')
          have hn1 : ¬ r.1 < k + 1 := by omega
          simp [hlt, hn1, heq]
    have hsum_eq : (∑ r : Fin N, (if r.1 < k + 1 then h.ofLp r • e r else 0).ofLp i) =
        (∑ r : Fin N, (if r.1 < k then h.ofLp r • e r else 0).ofLp i) +
        h.ofLp ⟨k, hk⟩ * if i = ⟨k, hk⟩ then 1 else 0 := by
      have h1 : ∀ r : Fin N, (if r.1 < k + 1 then h.ofLp r • e r else 0).ofLp i =
          (if r.1 < k then h.ofLp r • e r else 0).ofLp i +
          (if r = ⟨k, hk⟩ then (h.ofLp r • e r).ofLp i else 0) := by
        intro r
        by_cases hlt : r.1 < k
        · have hne : r ≠ ⟨k, hk⟩ := fun heq => by simp [heq] at hlt
          have hlt1 : r.1 < k + 1 := by omega
          simp [hlt, hlt1, hne]
        · by_cases heq : r = ⟨k, hk⟩
          · subst heq; simp
          · have hne : r.1 ≠ k := fun h' => heq (Fin.ext h')
            have hn1 : ¬ r.1 < k + 1 := by omega
            simp [hlt, hn1, heq]
      simp_rw [h1, Finset.sum_add_distrib]
      simp [e]
    simpa [e, Pi.single_apply] using hsum_eq
  -- Distance bound: for t ∈ uIcc 0 (h.ofLp k), ‖(p h k + t • e k) - x‖ ≤ ‖h‖
  have hdist_le : ∀ (h : EuclideanSpace ℝ (Fin N)) (k : Fin N) (t : ℝ),
      t ∈ Set.uIcc 0 (h.ofLp k) → ‖(p h k.1 + t • e k) - x‖ ≤ ‖h‖ := by
    intro h k t ht
    have ht_abs : |t| ≤ |h.ofLp k| := by
      rcases Set.mem_uIcc.mp ht with ⟨h0, h1⟩ | ⟨h1, h0⟩
      · rw [abs_of_nonneg h0, abs_of_nonneg (h0.trans h1)]; exact h1
      · rw [abs_of_nonpos h0, abs_of_nonpos (h1.trans h0)]; linarith
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
      EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_le_sum fun i _ => ?_
    have hcoord : ((p h k.1 + t • e k) - x).ofLp i =
        (if i.1 < k.1 then h.ofLp i else 0) + (if i = k then t else 0) := by
      have hsub : (p h k.1 + t • e k) - x =
          (∑ r : Fin N, if r.1 < k.1 then h.ofLp r • e r else 0) + t • e k := by
        simp only [p]; abel
      rw [hsub]
      simp only [WithLp.ofLp_add, Pi.add_apply, WithLp.ofLp_sum, Finset.sum_apply,
        WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, e, Pi.single_apply]
      have hsum : (∑ r : Fin N, (if r.1 < k.1 then h.ofLp r • WithLp.toLp 2 (Pi.single r (1 : ℝ)) else 0).ofLp i) =
          if i.1 < k.1 then h.ofLp i else 0 := by
        rw [Finset.sum_eq_single i]
        · by_cases hi : i.1 < k.1 <;> simp [hi]
        · intro r _ hri
          by_cases hr : r.1 < k.1 <;> simp [hr, hri.symm]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      rw [hsum]
      by_cases hik : i = k <;> simp [hik]
    rw [hcoord]
    simp only [Real.norm_eq_abs, sq_abs]
    by_cases hilt : i.1 < k.1
    · have hik : i ≠ k := fun heq => by simp [heq] at hilt
      simp [hilt, hik]
    · by_cases hik : i = k
      · subst hik
        simp only [lt_irrefl, ↓reduceIte, zero_add]
        nlinarith [sq_abs t, sq_abs (h.ofLp i), abs_nonneg t, abs_nonneg (h.ofLp i)]
      · simp [hilt, hik, sq_nonneg]
  -- Prove HasFDerivAt directly using hasFDerivAt_iff_isLittleO_nhds_zero
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  have hεN : 0 < ε / (N + 1 : ℝ) := div_pos hε (by positivity)
  have hδ_all : ∀ r : Fin N, ∃ δ > 0, ∀ z : EuclideanSpace ℝ (Fin N),
      ‖z - x‖ < δ → |dg r z - dg r x| ≤ ε / (N + 1 : ℝ) := by
    intro r
    have hc := Metric.continuousAt_iff.mp ((hcont r).continuousAt (x := x)) (ε / (N + 1 : ℝ)) hεN
    obtain ⟨δ, hδ, hball⟩ := hc
    exact ⟨δ, hδ, fun z hz => (hball (by simpa [dist_eq_norm] using hz)).le⟩
  choose δ hδ_pos hδ_bd using hδ_all
  by_cases hN0 : N = 0
  · subst hN0
    refine Filter.Eventually.of_forall fun h => ?_
    have hh0 : h = 0 := by ext i; exact Fin.elim0 i
    simp [hh0]
  · have hNpos : 0 < N := Nat.pos_of_ne_zero hN0
    let δ₁ : ℝ := Finset.univ.inf' ⟨⟨0, hNpos⟩, Finset.mem_univ _⟩ δ
    have hδ₁_pos : 0 < δ₁ := (Finset.lt_inf'_iff _).mpr fun r _ => hδ_pos r
    filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin N)) hδ₁_pos] with h hh
    rw [Metric.mem_ball, dist_zero_right] at hh
    -- Telescoping identity
    have htel : g (x + h) - g x = ∑ k : Fin N, (g (p h (k.1 + 1)) - g (p h k.1)) := by
      rw [← hpN h, ← hp0 h]
      have hsum_range : ∀ m : ℕ, g (p h m) - g (p h 0) =
          ∑ k ∈ Finset.range m, (g (p h (k + 1)) - g (p h k)) := by
        intro m
        induction m with
        | zero => simp
        | succ m ihm => rw [Finset.sum_range_succ, ← ihm]; ring
      rw [hsum_range N, Fin.sum_univ_eq_sum_range (fun k => g (p h (k + 1)) - g (p h k))]
    have hstep : ∀ k : Fin N, g (p h (k.1 + 1)) - g (p h k.1) - dg k x * h.ofLp k =
        ∫ t in (0 : ℝ)..(h.ofLp k), (dg k (p h k.1 + t • e k) - dg k x) := by
      intro k
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun t : ℝ => g (p h k.1 + t • e k))
        (f' := fun t : ℝ => dg k (p h k.1 + t • e k))
        (a := 0) (b := h.ofLp k)
        (fun t _ => hpart_t k (p h k.1) t)
        (((hcont k).comp (continuous_const.add (continuous_id.smul continuous_const))).intervalIntegrable _ _)
      have hp1 : p h (k.1 + 1) = p h k.1 + h.ofLp k • e k := hp_succ h k.1 k.2
      rw [hp1]
      rw [show g (p h k.1 + h.ofLp k • e k) - g (p h k.1) =
          g (p h k.1 + h.ofLp k • e k) - g (p h k.1 + (0 : ℝ) • e k) by simp, ← hftc]
      symm
      rw [intervalIntegral.integral_sub
        (f := fun t : ℝ => dg k (p h k.1 + t • e k)) (g := fun _ => dg k x)
        (((hcont k).comp (continuous_const.add (continuous_id.smul continuous_const))).intervalIntegrable _ _)
        intervalIntegrable_const, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm]
    have hdiff_eq : g (x + h) - g x - L h =
        ∑ k : Fin N, ∫ t in (0 : ℝ)..(h.ofLp k), (dg k (p h k.1 + t • e k) - dg k x) := by
      rw [htel, hL_apply, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun k _ => hstep k)
    rw [hdiff_eq]
    calc ‖∑ k : Fin N, ∫ t in (0 : ℝ)..(h.ofLp k), (dg k (p h k.1 + t • e k) - dg k x)‖
        ≤ ∑ k : Fin N, ‖∫ t in (0 : ℝ)..(h.ofLp k), (dg k (p h k.1 + t • e k) - dg k x)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ k : Fin N, (ε / (N + 1 : ℝ)) * |h.ofLp k - 0| := by
          refine Finset.sum_le_sum fun k _ => ?_
          refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => ?_
          have ht' : t ∈ Set.uIcc 0 (h.ofLp k) := Set.uIoc_subset_uIcc ht
          have hnorm_lt : ‖(p h k.1 + t • e k) - x‖ < δ k :=
            lt_of_le_of_lt (hdist_le h k t ht') (lt_of_lt_of_le hh (Finset.inf'_le _ (Finset.mem_univ k)))
          simpa [Real.norm_eq_abs] using hδ_bd k _ hnorm_lt
      _ ≤ ∑ _k : Fin N, (ε / (N + 1 : ℝ)) * ‖h‖ := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [sub_zero]
          refine mul_le_mul_of_nonneg_left ?_ hεN.le
          have hle := PiLp.norm_apply_le h k
          simpa [Real.norm_eq_abs] using hle
      _ = (N : ℝ) * ((ε / (N + 1 : ℝ)) * ‖h‖) := by simp
      _ ≤ ε * ‖h‖ := by
          have hfrac : (N : ℝ) * (ε / (N + 1 : ℝ)) ≤ ε := by
            rw [mul_div_assoc', div_le_iff₀ (by positivity : (0 : ℝ) < (N : ℝ) + 1)]
            nlinarith
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right hfrac (norm_nonneg h)

/-- All iterated directional derivatives of order `≤ K` of a smooth Gaussian process form a Gaussian process. -/
lemma isGaussianProcess_iteratedFDeriv {N n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {u : EuclideanSpace ℝ (Fin N) → Ω → EuclideanSpace ℝ (Fin n)}
    (hmeas : ∀ x, Measurable (u x))
    (hGP : IsGaussianProcess u μ)
    (hsmooth : ∀ᵐ s ∂μ, ContDiff ℝ ∞ (fun x => u x s)) :
    ∀ K : ℕ,
      let Idx := Σ k : Fin (K + 1), (Fin k.1 → EuclideanSpace ℝ (Fin N)) × EuclideanSpace ℝ (Fin N) × Fin n
      let P : Idx → Ω → ℝ := fun ⟨k, v, x, i⟩ s =>
        iteratedFDeriv ℝ k.1 (fun y => (u y s).ofLp i) x v
      (∀ idx, AEMeasurable (P idx) μ) ∧ IsGaussianProcess P μ := by
  intro K
  induction K with
  | zero =>
    dsimp only
    let P0 : (Σ k : Fin 1, (Fin k.1 → EuclideanSpace ℝ (Fin N)) × EuclideanSpace ℝ (Fin N) × Fin n) → Ω → ℝ :=
      fun ⟨k, v, x, i⟩ s => iteratedFDeriv ℝ k.1 (fun y => (u y s).ofLp i) x v
    have hP0_eq : ∀ (k : Fin 1) v x i s, P0 ⟨k, v, x, i⟩ s = (u x s).ofLp i := by
      intro k v x i s
      rcases k with ⟨k', hk'⟩
      have h0 : k' = 0 := by omega
      subst h0
      simp [P0, iteratedFDeriv_zero_apply]
    refine ⟨?_, ?_⟩
    · rintro ⟨k, v, x, i⟩
      have heq : P0 ⟨k, v, x, i⟩ = fun s => (u x s).ofLp i := funext (hP0_eq k v x i)
      change AEMeasurable (P0 ⟨k, v, x, i⟩) μ
      rw [heq]
      exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).comp
        (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ) :
          EuclideanSpace ℝ (Fin n) →L[ℝ] (Fin n → ℝ))).continuous.measurable.comp (hmeas x)
        |>.aemeasurable
    · refine IsGaussianProcess.of_isGaussianProcess hGP ?_
      rintro ⟨k, v, x, i⟩
      let pr : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).comp
          (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ) :
            EuclideanSpace ℝ (Fin n) →L[ℝ] (Fin n → ℝ))
      let L : (({x} : Finset (EuclideanSpace ℝ (Fin N))) → EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ :=
        pr.comp (ContinuousLinearMap.proj (R := ℝ) ⟨x, Finset.mem_singleton_self x⟩)
      exact ⟨{x}, L, fun s => by simpa [L, pr] using hP0_eq k v x i s⟩
  | succ K ih =>
    dsimp only at ih ⊢
    obtain ⟨ih_meas, ih_GP⟩ := ih
    let IdxK := Σ k : Fin (K + 1), (Fin k.1 → EuclideanSpace ℝ (Fin N)) × EuclideanSpace ℝ (Fin N) × Fin n
    let PK : IdxK → Ω → ℝ := fun ⟨k, v, x, i⟩ s =>
      iteratedFDeriv ℝ k.1 (fun y => (u y s).ofLp i) x v
    let Idx1 := Σ k : Fin (K + 2), (Fin k.1 → EuclideanSpace ℝ (Fin N)) × EuclideanSpace ℝ (Fin N) × Fin n
    let P1 : Idx1 → Ω → ℝ := fun ⟨k, v, x, i⟩ s =>
      iteratedFDeriv ℝ k.1 (fun y => (u y s).ofLp i) x v
    -- Difference quotient sequence Q m : Idx1 → Ω → ℝ
    let Q : ℕ → Idx1 → Ω → ℝ := fun m ⟨k, v, x, i⟩ s =>
      if hk : k.1 < K + 1 then
        PK ⟨⟨k.1, hk⟩, v, x, i⟩ s
      else
        have hkeq : k.1 = K + 1 := by omega
        let v' : Fin (K + 1) → EuclideanSpace ℝ (Fin N) := fun j => v (j.cast hkeq.symm)
        let w : EuclideanSpace ℝ (Fin N) := v' 0
        let vtail : Fin K → EuclideanSpace ℝ (Fin N) := Fin.tail v'
        ((m + 1 : ℝ)) *
          (PK ⟨⟨K, Nat.lt_succ_self K⟩, vtail, x + ((m + 1 : ℝ)⁻¹) • w, i⟩ s -
           PK ⟨⟨K, Nat.lt_succ_self K⟩, vtail, x, i⟩ s)
    have hQ_GP : ∀ m, IsGaussianProcess (Q m) μ := by
      intro m
      refine IsGaussianProcess.of_isGaussianProcess ih_GP ?_
      rintro ⟨k, v, x, i⟩
      by_cases hk : k.1 < K + 1
      · let a : IdxK := ⟨⟨k.1, hk⟩, v, x, i⟩
        have hk' : k.1 ≤ K := by omega
        exact ⟨{a}, ContinuousLinearMap.proj (R := ℝ) ⟨a, Finset.mem_singleton_self a⟩,
          fun s => by simp [Q, hk', a, PK]⟩
      · have hkeq : k.1 = K + 1 := by omega
        have hk' : ¬ k.1 ≤ K := by omega
        let v' : Fin (K + 1) → EuclideanSpace ℝ (Fin N) := fun j => v (j.cast hkeq.symm)
        let w : EuclideanSpace ℝ (Fin N) := v' 0
        let vtail : Fin K → EuclideanSpace ℝ (Fin N) := Fin.tail v'
        let a₁ : IdxK := ⟨⟨K, Nat.lt_succ_self K⟩, vtail, x + ((m + 1 : ℝ)⁻¹) • w, i⟩
        let a₂ : IdxK := ⟨⟨K, Nat.lt_succ_self K⟩, vtail, x, i⟩
        let I : Finset IdxK := {a₁, a₂}
        let L : (I → ℝ) →L[ℝ] ℝ :=
          ((m + 1 : ℝ)) • (ContinuousLinearMap.proj (R := ℝ) ⟨a₁, by simp [I]⟩ -
            ContinuousLinearMap.proj (R := ℝ) ⟨a₂, by simp [I]⟩)
        refine ⟨I, L, fun s => ?_⟩
        simp [Q, hk', L, a₁, a₂, v', w, vtail, PK]
    have hQ_meas : ∀ m idx, AEMeasurable (Q m idx) μ := fun m idx =>
      ((hQ_GP m).hasGaussianLaw {idx}).aemeasurable |> fun h =>
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ({idx} : Finset Idx1) => ℝ)
          ⟨idx, Finset.mem_singleton_self idx⟩).continuous.measurable.comp_aemeasurable h
    have hQ_tend : ∀ idx : Idx1, ∀ᵐ s ∂μ, Tendsto (fun m => Q m idx s) atTop (𝓝 (P1 idx s)) := by
      rintro ⟨k, v, x, i⟩
      by_cases hk : k.1 < K + 1
      · have hk' : k.1 ≤ K := by omega
        refine Filter.Eventually.of_forall fun s => ?_
        have : (fun m => Q m ⟨k, v, x, i⟩ s) = fun _ => P1 ⟨k, v, x, i⟩ s := by
          ext m; simp [Q, hk', PK, P1]
        rw [this]
        exact tendsto_const_nhds
      · have hkeq : k.1 = K + 1 := by omega
        let v' : Fin (K + 1) → EuclideanSpace ℝ (Fin N) := fun j => v (j.cast hkeq.symm)
        let w : EuclideanSpace ℝ (Fin N) := v' 0
        let vtail : Fin K → EuclideanSpace ℝ (Fin N) := Fin.tail v'
        filter_upwards [hsmooth] with s hs
        let pr : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).comp
            (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ) :
              EuclideanSpace ℝ (Fin n) →L[ℝ] (Fin n → ℝ))
        have hf_cd : ContDiff ℝ ∞ (fun y => (u y s).ofLp i) := pr.contDiff.comp hs
        have hiter_cd : ContDiff ℝ (1 : ℕ) (iteratedFDeriv ℝ K (fun y => (u y s).ofLp i)) :=
          (hf_cd.of_le (WithTop.coe_le_coe.mpr le_top)).iteratedFDeriv_right
            (by norm_cast)
        let ev : (EuclideanSpace ℝ (Fin N) [×K]→L[ℝ] ℝ) →L[ℝ] ℝ :=
          ContinuousMultilinearMap.apply ℝ (fun _ : Fin K => EuclideanSpace ℝ (Fin N)) ℝ vtail
        let φ : ℝ → ℝ := fun t => ev (iteratedFDeriv ℝ K (fun y => (u y s).ofLp i) (x + t • w))
        have hdiff_iter : DifferentiableAt ℝ (iteratedFDeriv ℝ K (fun y => (u y s).ofLp i)) x :=
          hiter_cd.contDiffAt.differentiableAt (by simp)
        have hline : HasDerivAt (fun t : ℝ => x + t • w) w 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add x
        have hcomp1 : HasDerivAt (fun t : ℝ => iteratedFDeriv ℝ K (fun y => (u y s).ofLp i) (x + t • w))
            (fderiv ℝ (iteratedFDeriv ℝ K (fun y => (u y s).ofLp i)) x w) 0 := by
          have hdiff' : HasFDerivAt (iteratedFDeriv ℝ K (fun y => (u y s).ofLp i))
              (fderiv ℝ (iteratedFDeriv ℝ K (fun y => (u y s).ofLp i)) x) (x + (0 : ℝ) • w) := by
            simpa using hdiff_iter.hasFDerivAt
          exact hdiff'.comp_hasDerivAt 0 hline
        have hφ_deriv : HasDerivAt φ
            (ev (fderiv ℝ (iteratedFDeriv ℝ K (fun y => (u y s).ofLp i)) x w)) 0 :=
          ev.hasFDerivAt.comp_hasDerivAt 0 hcomp1
        have hval_eq : ev (fderiv ℝ (iteratedFDeriv ℝ K (fun y => (u y s).ofLp i)) x w) =
            P1 ⟨k, v, x, i⟩ s := by
          have h1 : iteratedFDeriv ℝ (K + 1) (fun y => (u y s).ofLp i) x v' =
              ev (fderiv ℝ (iteratedFDeriv ℝ K (fun y => (u y s).ofLp i)) x w) := by
            rw [iteratedFDeriv_succ_apply_left]; rfl
          rw [← h1]
          cases k with
          | mk k' hk' =>
            dsimp only at hkeq
            subst hkeq
            rfl
        have hslope := hφ_deriv.tendsto_slope_zero_right
        have hseq_pos : Tendsto (fun m : ℕ => ((m + 1 : ℝ)⁻¹)) atTop (𝓝[>] (0 : ℝ)) := by
          rw [tendsto_nhdsWithin_iff]
          refine ⟨?_, Eventually.of_forall fun m => by change 0 < ((m : ℝ) + 1)⁻¹; positivity⟩
          simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
        have hlim := hslope.comp hseq_pos
        rw [hval_eq] at hlim
        have hQ_eq : (fun m : ℕ => Q m ⟨k, v, x, i⟩ s) =
            fun m : ℕ => ((m + 1 : ℝ)⁻¹)⁻¹ • (φ (0 + ((m + 1 : ℝ)⁻¹)) - φ 0) := by
          ext m
          simp only [Q, hk, ↓reduceDIte, PK, smul_eq_mul, inv_inv, zero_add,
            φ, ev, ContinuousMultilinearMap.apply_apply, zero_smul, add_zero, v', w, vtail]
        rw [hQ_eq]
        simpa only [Function.comp_def] using hlim
    have hP1_meas : ∀ idx, AEMeasurable (P1 idx) μ := fun idx =>
      aemeasurable_of_tendsto_metrizable_ae atTop (fun m => hQ_meas m idx) (hQ_tend idx)
    exact ⟨hP1_meas, isGaussianProcess_of_tendsto_ae hQ_GP hP1_meas hQ_tend⟩

/-- The cross-covariance map `x ↦ cov[u x · i, u x₀ · j; μ]` is `C^∞`. -/
lemma contDiff_cov_map {N n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {u : EuclideanSpace ℝ (Fin N) → Ω → EuclideanSpace ℝ (Fin n)}
    (hmeas : ∀ x, Measurable (u x))
    (hGP : IsGaussianProcess u μ)
    (hsmooth : ∀ᵐ s ∂μ, ContDiff ℝ ∞ (fun x => u x s))
    (x₀ : EuclideanSpace ℝ (Fin N)) (i j : Fin n) :
    ContDiff ℝ ∞ (fun x => cov[fun s => (u x s).ofLp i, fun s => (u x₀ s).ofLp j; μ]) := by
  let D : ∀ k : ℕ, (Fin k → EuclideanSpace ℝ (Fin N)) → EuclideanSpace ℝ (Fin N) → Ω → ℝ :=
    fun k v x s => iteratedFDeriv ℝ k (fun y => (u y s).ofLp i) x v
  let Z : Ω → ℝ := fun s => (u x₀ s).ofLp j
  let C : ∀ k : ℕ, (Fin k → EuclideanSpace ℝ (Fin N)) → EuclideanSpace ℝ (Fin N) → ℝ :=
    fun k v x => cov[D k v x, Z; μ]
  -- Helper: any finite linear combination of D k v x and Z has Gaussian law
  have hD_GP := isGaussianProcess_iteratedFDeriv hmeas hGP hsmooth
  have hZ_eq : ∀ s, Z s = iteratedFDeriv ℝ 0 (fun y => (u y s).ofLp j) x₀ Fin.elim0 := by
    intro s; simp [Z, iteratedFDeriv_zero_apply]
  have hjoint_G : ∀ (k : ℕ) (v : Fin k → EuclideanSpace ℝ (Fin N)) (x : EuclideanSpace ℝ (Fin N)),
      HasGaussianLaw (D k v x) μ ∧ HasGaussianLaw Z μ ∧ HasGaussianLaw (fun s => D k v x s + Z s) μ := by
    intro k v x
    obtain ⟨_, hGPk⟩ := hD_GP k
    let a : Σ r : Fin (k + 1), (Fin r.1 → EuclideanSpace ℝ (Fin N)) × EuclideanSpace ℝ (Fin N) × Fin n :=
      ⟨⟨k, Nat.lt_succ_self k⟩, v, x, i⟩
    let b : Σ r : Fin (k + 1), (Fin r.1 → EuclideanSpace ℝ (Fin N)) × EuclideanSpace ℝ (Fin N) × Fin n :=
      ⟨⟨0, Nat.succ_pos k⟩, Fin.elim0, x₀, j⟩
    have hpair := hGPk.hasGaussianLaw {a, b}
    have ha : HasGaussianLaw (D k v x) μ := by
      have := hpair.map_fun (ContinuousLinearMap.proj (R := ℝ) ⟨a, by simp⟩)
      exact this
    have hb : HasGaussianLaw Z μ :=
      hasGaussianLaw_congr (hpair.map_fun (ContinuousLinearMap.proj (R := ℝ) ⟨b, by simp⟩)) fun s => by
        simp only [ContinuousLinearMap.proj_apply, Finset.restrict_def]
        simp [b, Z, iteratedFDeriv_zero_apply]
    have hab : HasGaussianLaw (fun s => D k v x s + Z s) μ := by
      let L : (({a, b} : Finset _) → ℝ) →L[ℝ] ℝ :=
        ContinuousLinearMap.proj (R := ℝ) ⟨a, by simp⟩ +
        ContinuousLinearMap.proj (R := ℝ) ⟨b, by simp⟩
      exact hasGaussianLaw_congr (hpair.map_fun L) fun s => by
        simp only [L, add_apply, ContinuousLinearMap.proj_apply, Finset.restrict_def]
        simp [a, b, D, Z, iteratedFDeriv_zero_apply]
    exact ⟨ha, hb, hab⟩
  -- Continuity of C k v for every k, v
  have hC_cont : ∀ (k : ℕ) (v : Fin k → EuclideanSpace ℝ (Fin N)), Continuous (C k v) := by
    intro k v
    rw [continuous_iff_seqContinuous]
    intro xn x hxn
    refine tendsto_cov_of_tendsto_ae
      (fun m => (hjoint_G k v (xn m)).1)
      (fun _ => (hjoint_G k v x).2.1)
      (fun m => (hjoint_G k v (xn m)).2.2)
      (hjoint_G k v x).1.aemeasurable
      (hjoint_G k v x).2.1.aemeasurable
      ?_
      (Eventually.of_forall fun _ => tendsto_const_nhds)
    filter_upwards [hsmooth] with s hs
    let pr : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).comp
        (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ) :
          EuclideanSpace ℝ (Fin n) →L[ℝ] (Fin n → ℝ))
    have hcont_s : Continuous (iteratedFDeriv ℝ k (fun y => (u y s).ofLp i)) :=
      ((pr.contDiff.comp hs).of_le (WithTop.coe_le_coe.mpr le_top)).continuous_iteratedFDeriv
        (m := k) le_rfl
    let ev : (EuclideanSpace ℝ (Fin N) [×k]→L[ℝ] ℝ) →L[ℝ] ℝ :=
      ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => EuclideanSpace ℝ (Fin N)) ℝ v
    exact (ev.continuous.comp hcont_s).continuousAt.tendsto.comp hxn
  -- Directional derivative of C k v along w at x equals C (k + 1) (Fin.cons w v) x
  have hC_dir : ∀ (k : ℕ) (v : Fin k → EuclideanSpace ℝ (Fin N))
      (w x : EuclideanSpace ℝ (Fin N)),
      HasDerivAt (fun t : ℝ => C k v (x + t • w)) (C (k + 1) (Fin.cons w v) x) 0 := by
    intro k v w x
    rw [hasDerivAt_iff_tendsto_slope_zero]
    refine tendsto_iff_seq_tendsto.mpr fun t ht => ?_
    have ht0 : Tendsto t atTop (𝓝 0) := tendsto_nhds_of_tendsto_nhdsWithin ht
    have htne : ∀ᶠ m in atTop, t m ≠ 0 := by
      have := ht.eventually self_mem_nhdsWithin
      exact this
    obtain ⟨M, hM⟩ := eventually_atTop.mp htne
    -- Shift sequence by M so t (m + M) ≠ 0 for all m
    let t' : ℕ → ℝ := fun m => t (m + M)
    have ht'0 : Tendsto t' atTop (𝓝 0) := ht0.comp (tendsto_add_atTop_nat M)
    have ht'ne : ∀ m, t' m ≠ 0 := fun m => hM (m + M) (Nat.le_add_left M m)
    -- Show slope at t' m converges, then shift back
    suffices hshift : Tendsto (fun m => (t' m)⁻¹ * (C k v (x + t' m • w) - C k v x))
        atTop (𝓝 (C (k + 1) (Fin.cons w v) x)) by
      have heq : (fun m => (t' m)⁻¹ * (C k v (x + t' m • w) - C k v x)) =
          fun m => (t (m + M))⁻¹ • (C k v (x + t (m + M) • w) - C k v x) := by
        ext m; simp [t', smul_eq_mul]
      rw [heq] at hshift
      have hback := (tendsto_add_atTop_iff_nat (f := fun m => (t m)⁻¹ • (C k v (x + t m • w) - C k v x)) M).mp hshift
      simpa [Function.comp_def, zero_smul, add_zero] using hback
    -- Rewrite slope of C as covariance of difference quotient with Z
    let DQ : ℕ → Ω → ℝ := fun m s => (t' m)⁻¹ * (D k v (x + t' m • w) s - D k v x s)
    have hcov_eq : ∀ m, (t' m)⁻¹ * (C k v (x + t' m • w) - C k v x) = cov[DQ m, Z; μ] := by
      intro m
      simp only [C, DQ]
      rw [covariance_const_mul_left,
        covariance_fun_sub_left (hjoint_G k v (x + t' m • w)).1.memLp_two
          (hjoint_G k v x).1.memLp_two (hjoint_G k v x).2.1.memLp_two]
    simp_rw [hcov_eq]
    -- Show DQ m and DQ m + Z have Gaussian law from hD_GP k
    obtain ⟨_, hGPk⟩ := hD_GP k
    have hDQ_G : ∀ m, HasGaussianLaw (DQ m) μ ∧ HasGaussianLaw (fun s => DQ m s + Z s) μ := by
      intro m
      let a₁ : Σ r : Fin (k + 1), (Fin r.1 → EuclideanSpace ℝ (Fin N)) × EuclideanSpace ℝ (Fin N) × Fin n :=
        ⟨⟨k, Nat.lt_succ_self k⟩, v, x + t' m • w, i⟩
      let a₂ : Σ r : Fin (k + 1), (Fin r.1 → EuclideanSpace ℝ (Fin N)) × EuclideanSpace ℝ (Fin N) × Fin n :=
        ⟨⟨k, Nat.lt_succ_self k⟩, v, x, i⟩
      let b : Σ r : Fin (k + 1), (Fin r.1 → EuclideanSpace ℝ (Fin N)) × EuclideanSpace ℝ (Fin N) × Fin n :=
        ⟨⟨0, Nat.succ_pos k⟩, Fin.elim0, x₀, j⟩
      have htri := hGPk.hasGaussianLaw {a₁, a₂, b}
      let L1 : (({a₁, a₂, b} : Finset _) → ℝ) →L[ℝ] ℝ :=
        (t' m)⁻¹ • (ContinuousLinearMap.proj (R := ℝ) ⟨a₁, by simp⟩ -
          ContinuousLinearMap.proj (R := ℝ) ⟨a₂, by simp⟩)
      let L2 : (({a₁, a₂, b} : Finset _) → ℝ) →L[ℝ] ℝ :=
        L1 + ContinuousLinearMap.proj (R := ℝ) ⟨b, by simp⟩
      refine ⟨?_, ?_⟩
      · exact hasGaussianLaw_congr (htri.map_fun L1) fun s => by
          simp only [L1, smul_apply, sub_apply,
            ContinuousLinearMap.proj_apply, Finset.restrict_def, smul_eq_mul]
          simp [a₁, a₂, DQ, D]
      · exact hasGaussianLaw_congr (htri.map_fun L2) fun s => by
          simp only [L2, L1, add_apply, smul_apply,
            sub_apply, ContinuousLinearMap.proj_apply, Finset.restrict_def, smul_eq_mul]
          simp [a₁, a₂, b, DQ, D, Z, iteratedFDeriv_zero_apply]
    refine tendsto_cov_of_tendsto_ae (fun m => (hDQ_G m).1) (fun _ => (hjoint_G k v x).2.1)
      (fun m => (hDQ_G m).2) (hjoint_G (k + 1) (Fin.cons w v) x).1.aemeasurable
      (hjoint_G k v x).2.1.aemeasurable ?_ (Eventually.of_forall fun _ => tendsto_const_nhds)
    filter_upwards [hsmooth] with s hs
    let pr : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).comp
        (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ) :
          EuclideanSpace ℝ (Fin n) →L[ℝ] (Fin n → ℝ))
    have hiter_cd : ContDiff ℝ (1 : ℕ) (iteratedFDeriv ℝ k (fun y => (u y s).ofLp i)) :=
      ((pr.contDiff.comp hs).of_le (WithTop.coe_le_coe.mpr le_top)).iteratedFDeriv_right
        (by norm_cast)
    let ev : (EuclideanSpace ℝ (Fin N) [×k]→L[ℝ] ℝ) →L[ℝ] ℝ :=
      ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => EuclideanSpace ℝ (Fin N)) ℝ v
    have hline : HasDerivAt (fun r : ℝ => x + r • w) w 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add x
    have hφ : HasDerivAt (fun r : ℝ => D k v (x + r • w) s) (D (k + 1) (Fin.cons w v) x s) 0 := by
      have hdiff' : HasFDerivAt (iteratedFDeriv ℝ k (fun y => (u y s).ofLp i))
          (fderiv ℝ (iteratedFDeriv ℝ k (fun y => (u y s).ofLp i)) x) (x + (0 : ℝ) • w) := by
        simpa using (hiter_cd.contDiffAt.differentiableAt (by simp)).hasFDerivAt
      have h1 := hdiff'.comp_hasDerivAt 0 hline
      have h2 := ev.hasFDerivAt.comp_hasDerivAt 0 h1
      have hev : ev (fderiv ℝ (iteratedFDeriv ℝ k (fun y => (u y s).ofLp i)) x w) =
          D (k + 1) (Fin.cons w v) x s := by
        simp only [D, ev, ContinuousMultilinearMap.apply_apply, iteratedFDeriv_succ_apply_left,
          Fin.cons_zero, Fin.tail_cons]
      rwa [hev] at h2
    have hslope := hasDerivAt_iff_tendsto_slope_zero.mp hφ
    have ht'_within : Tendsto t' atTop (𝓝[≠] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨ht'0, Eventually.of_forall ht'ne⟩
    simpa only [Function.comp_def, DQ, zero_add, zero_smul, add_zero, smul_eq_mul] using hslope.comp ht'_within
  -- Prove by induction on m that ∀ k v, ContDiff ℝ (m : ℕ) (C k v)
  have hC_cd : ∀ (m : ℕ) (k : ℕ) (v : Fin k → EuclideanSpace ℝ (Fin N)), ContDiff ℝ (m : ℕ) (C k v) := by
    intro m
    induction m with
    | zero =>
      intro k v
      exact contDiff_zero.mpr (hC_cont k v)
    | succ m ihm =>
      intro k v
      rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_fderiv_apply]
      have hfderiv : ∀ x, HasFDerivAt (C k v)
          (∑ r : Fin N, (C (k + 1) (Fin.cons (WithLp.toLp 2 (Pi.single r 1)) v) x) •
            ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => ℝ) r).comp
              (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin N => ℝ) :
                EuclideanSpace ℝ (Fin N) →L[ℝ] (Fin N → ℝ)))) x := fun x =>
        hasFDerivAt_of_continuous_partials
          (fun r => hC_cont (k + 1) (Fin.cons (WithLp.toLp 2 (Pi.single r 1)) v))
          (fun r y => hC_dir k v (WithLp.toLp 2 (Pi.single r 1)) y) x
      refine ⟨fun x => (hfderiv x).differentiableAt, fun h => by simp at h, fun w => ?_⟩
      have heq : (fun x => fderiv ℝ (C k v) x w) =
          fun x => ∑ r : Fin N, C (k + 1) (Fin.cons (WithLp.toLp 2 (Pi.single r 1)) v) x * w.ofLp r := by
        ext x
        rw [(hfderiv x).fderiv]
        simp [smul_eq_mul]
      rw [heq]
      exact ContDiff.sum fun r _ => (ihm (k + 1) _).mul contDiff_const
  rw [contDiff_infty]
  intro m
  have heq : (fun x => cov[fun s => (u x s).ofLp i, fun s => (u x₀ s).ofLp j; μ]) = C 0 Fin.elim0 := by
    ext x; simp [C, D, Z, iteratedFDeriv_zero_apply]
  rw [heq]
  exact hC_cd m 0 Fin.elim0

/-- If `Z : Ω → EuclideanSpace ℝ (Fin n)` is Gaussian with `(μ.map Z) ≪ volume`, its covariance matrix
is invertible (`det ≠ 0`). -/
lemma covMatrix_det_ne_zero {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Z : Ω → EuclideanSpace ℝ (Fin n)}
    (hZ_meas : Measurable Z) (hZ_G : HasGaussianLaw Z μ)
    (hac : (Measure.map Z μ).AbsolutelyContinuous volume) :
    (Matrix.of fun i j : Fin n => cov[fun s => (Z s).ofLp i, fun s => (Z s).ofLp j; μ]).det ≠ 0 := by
  let S0 : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.of fun i j => cov[fun s => (Z s).ofLp i, fun s => (Z s).ofLp j; μ]
  intro hdet
  obtain ⟨a, ha_ne, ha_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  -- Coordinate projections Z_i are in MemLp · 2 μ
  have hZi_G : ∀ i : Fin n, HasGaussianLaw (fun s => (Z s).ofLp i) μ := fun i =>
    hZ_G.map_fun ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).comp
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ) :
        EuclideanSpace ℝ (Fin n) →L[ℝ] (Fin n → ℝ)))
  have hZi_lp : ∀ i : Fin n, MemLp (fun s => (Z s).ofLp i) 2 μ := fun i => (hZi_G i).memLp_two
  let L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
    ∑ i : Fin n, (a i) • ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).comp
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ) :
        EuclideanSpace ℝ (Fin n) →L[ℝ] (Fin n → ℝ)))
  let Y : Ω → ℝ := fun s => L (Z s)
  have hY_eq : ∀ s, Y s = ∑ i : Fin n, a i * (Z s).ofLp i := fun s => by simp [Y, L, smul_eq_mul]
  have hY_G : HasGaussianLaw Y μ := hZ_G.map_fun L
  have hY_var0 : Var[Y; μ] = 0 := by
    rw [← covariance_self hY_G.aemeasurable]
    have h1 : cov[Y, Y; μ] = ∑ i : Fin n, ∑ j : Fin n,
        cov[fun s => a i * (Z s).ofLp i, fun s => a j * (Z s).ofLp j; μ] := by
      have hYfun : Y = fun s => ∑ i : Fin n, a i * (Z s).ofLp i := funext hY_eq
      rw [hYfun]
      exact covariance_fun_sum_fun_sum (fun i => (hZi_lp i).const_mul (a i))
        (fun j => (hZi_lp j).const_mul (a j))
    rw [h1]
    calc ∑ i : Fin n, ∑ j : Fin n, cov[fun s => a i * (Z s).ofLp i, fun s => a j * (Z s).ofLp j; μ]
        = ∑ i : Fin n, a i * (∑ j : Fin n, S0 i j * a j) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [covariance_const_mul_left, covariance_const_mul_right]
          simp only [S0, Matrix.of_apply]; ring
      _ = ∑ i : Fin n, a i * (S0.mulVec a) i := rfl
      _ = 0 := by simp only [S0, ha_mul, Pi.zero_apply, mul_zero, Finset.sum_const_zero]
  -- Since Var[Y; μ] = 0, Y =ᵐ μ[Y]
  let c : ℝ := ∫ s, Y s ∂μ
  have hY_ae : ∀ᵐ s ∂μ, Y s = c := by
    rw [variance_eq_integral hY_G.aemeasurable] at hY_var0
    have hint_sq : Integrable (fun s => (Y s - c) ^ 2) μ := by
      have hsub : MemLp (fun s => Y s - c) 2 μ := hY_G.memLp_two.sub (memLp_const c)
      exact (hsub.integrable_mul hsub).congr (Eventually.of_forall fun s => by simp [Pi.mul_apply, sq])
    have hae0 := (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun s => sq_nonneg _) hint_sq).mp hY_var0
    filter_upwards [hae0] with s hs
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hs)
  -- Define hyperplane H = {z | L z = c}; it has volume 0 but (μ.map Z) H = 1!
  let H : Set (EuclideanSpace ℝ (Fin n)) := {z | L z = c}
  have hH_meas : MeasurableSet H := isClosed_eq L.continuous continuous_const |>.measurableSet
  have ha_ex : ∃ i₀ : Fin n, a i₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    exact ha_ne (funext hall)
  obtain ⟨i₀, hi₀⟩ := ha_ex
  let z₀ : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (Pi.single i₀ (c / a i₀))
  have hLz₀ : L z₀ = c := by
    simp only [L, z₀, sum_apply, smul_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
      smul_eq_mul]
    simp [mul_div_cancel₀ _ hi₀]
  have hker_ne : LinearMap.ker L.toLinearMap ≠ ⊤ := by
    intro htop
    have hmem : WithLp.toLp 2 (Pi.single i₀ (1 : ℝ)) ∈ LinearMap.ker L.toLinearMap := by
      rw [htop]; trivial
    have hL1 : L (WithLp.toLp 2 (Pi.single i₀ (1 : ℝ))) = a i₀ := by
      simp [L, smul_eq_mul]
    exact hi₀ (hL1 ▸ hmem)
  have hvol_H : volume H = 0 := by
    have hH_eq : H = (fun z => z - z₀) ⁻¹' (LinearMap.ker L.toLinearMap : Set (EuclideanSpace ℝ (Fin n))) := by
      ext z
      simp only [H, Set.mem_ofPred_eq, Set.mem_preimage, SetLike.mem_coe, LinearMap.mem_ker,
        ContinuousLinearMap.coe_coe, map_sub, hLz₀, sub_eq_zero]
    rw [hH_eq]
    have hsub_eq : (fun z => z - z₀) = fun z => z + (-z₀) := by ext z; abel
    rw [hsub_eq, measure_preimage_add_right]
    exact Measure.addHaar_submodule volume (LinearMap.ker L.toLinearMap) hker_ne
  have hmap_zero : Measure.map Z μ H = 0 := hac hvol_H
  rw [Measure.map_apply hZ_meas hH_meas] at hmap_zero
  have hcompl_zero : μ (Z ⁻¹' H)ᶜ = 0 := by
    rw [show (Z ⁻¹' H)ᶜ = {s | ¬ (Z s ∈ H)} from rfl, ← ae_iff]
    filter_upwards [hY_ae] with s hs
    exact hs
  have huniv : μ Set.univ = 0 := by
    have h1 : μ Set.univ ≤ μ (Z ⁻¹' H) + μ (Z ⁻¹' H)ᶜ := by
      rw [← Set.union_compl_self (Z ⁻¹' H)]; exact measure_union_le _ _
    rw [hmap_zero, hcompl_zero, add_zero] at h1
    exact le_antisymm h1 bot_le
  have h1 : (1 : ℝ≥0∞) = 0 := by rw [← measure_univ (μ := μ), huniv]
  exact one_ne_zero h1

/-- **Modules 2 & 3 Combined**: At any `x₀ : E_N`, there is `δ > 0`, smooth `A : E_N → (E_n →L[ℝ] E_n)`,
smooth inverse `Ainv` on `ball x₀ (2 * δ)`, such that for ANY countable family `q : ℕ → E_N`,
the residual process `v x s := u x s - A x (u x₀ s)` sampled along `q` is independent of `u x₀`! -/
theorem exists_smooth_decomp_and_indep {N n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {u : EuclideanSpace ℝ (Fin N) → Ω → EuclideanSpace ℝ (Fin n)}
    (hmeas : ∀ x, Measurable (u x))
    (hGP : IsGaussianProcess u μ)
    (hsmooth : ∀ᵐ s ∂μ, ContDiff ℝ ∞ (fun x => u x s))
    (hac : ∀ x, (Measure.map (u x) μ).AbsolutelyContinuous volume)
    (x₀ : EuclideanSpace ℝ (Fin N)) :
    ∃ (δ : ℝ) (A Ainv : EuclideanSpace ℝ (Fin N) → (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))),
      0 < δ ∧
      ContDiff ℝ ∞ A ∧
      ContDiffOn ℝ ∞ Ainv (Metric.ball x₀ (2 * δ)) ∧
      (∀ x ∈ Metric.ball x₀ (2 * δ),
        (A x).comp (Ainv x) = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) ∧
        (Ainv x).comp (A x) = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) ∧
      (∀ q : ℕ → EuclideanSpace ℝ (Fin N),
        IndepFun (fun s (m : ℕ) => u (q m) s - A (q m) (u x₀ s)) (u x₀) μ) := by
  let Z : Ω → EuclideanSpace ℝ (Fin n) := u x₀
  have hZ_G : HasGaussianLaw Z μ := by
    have h1 := hGP.hasGaussianLaw {x₀}
    exact h1.map_fun (ContinuousLinearMap.proj (R := ℝ) ⟨x₀, Finset.mem_singleton_self x₀⟩)
  let S0 : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.of fun i j => cov[fun s => (Z s).ofLp i, fun s => (Z s).ofLp j; μ]
  have hdet : S0.det ≠ 0 := covMatrix_det_ne_zero (hmeas x₀) hZ_G (hac x₀)
  let Sinv : Matrix (Fin n) (Fin n) ℝ := S0⁻¹
  have hS_mul : Sinv * S0 = 1 := Matrix.nonsing_inv_mul S0 (isUnit_iff_ne_zero.mpr hdet)
  have hC_cd : ∀ i j : Fin n,
      ContDiff ℝ ∞ (fun x => cov[fun s => (u x s).ofLp i, fun s => (Z s).ofLp j; μ]) :=
    fun i j => contDiff_cov_map hmeas hGP hsmooth x₀ i j
  let Cmat : EuclideanSpace ℝ (Fin N) → Matrix (Fin n) (Fin n) ℝ :=
    fun x => Matrix.of fun i j => cov[fun s => (u x s).ofLp i, fun s => (Z s).ofLp j; μ]
  let Mmat : EuclideanSpace ℝ (Fin N) → Matrix (Fin n) (Fin n) ℝ :=
    fun x => Cmat x * Sinv
  have hM_cd : ∀ i j : Fin n, ContDiff ℝ ∞ (fun x => Mmat x i j) := by
    intro i j
    have heq : (fun x => Mmat x i j) = fun x => ∑ k : Fin n, Cmat x i k * Sinv k j := by
      ext x; simp [Mmat, Matrix.mul_apply]
    rw [heq]
    exact ContDiff.sum fun k _ => (hC_cd i k).mul contDiff_const
  let eN : EuclideanSpace ℝ (Fin n) ≃L[ℝ] (Fin n → ℝ) :=
    PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)
  let basisCLM : Fin n → Fin n → (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :=
    fun i j => ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j).comp
      (eN : EuclideanSpace ℝ (Fin n) →L[ℝ] (Fin n → ℝ))).smulRight
        (WithLp.toLp 2 (Pi.single i (1 : ℝ)))
  let A : EuclideanSpace ℝ (Fin N) → (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :=
    fun x => ∑ i : Fin n, ∑ j : Fin n, (Mmat x i j) • basisCLM i j
  have hA_cd : ContDiff ℝ ∞ A :=
    ContDiff.sum fun i _ => ContDiff.sum fun j _ => (hM_cd i j).smul contDiff_const
  have hA_apply : ∀ x z i, (A x z).ofLp i = ∑ j : Fin n, Mmat x i j * z.ofLp j := by
    intro x z i
    simp only [A, basisCLM, sum_apply, smul_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul,
      Pi.smul_apply, smul_eq_mul, Pi.single_apply, eN]
    rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hki; simp [hki.symm]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hA_x₀ : A x₀ = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) := by
    have hMx₀ : Mmat x₀ = 1 := by
      have hCx₀ : Cmat x₀ = S0 := rfl
      simp only [Mmat, hCx₀]
      exact Matrix.mul_nonsing_inv S0 (isUnit_iff_ne_zero.mpr hdet)
    ext z i
    rw [hA_apply, hMx₀]
    simp [Matrix.one_apply]
  -- Since A x₀ = 1 is a unit and Units.isOpen holds in End(E_n), pick δ > 0 so A x is a unit on ball x₀ (2 * δ)
  have hopen_unit : IsOpen (A ⁻¹' {T | IsUnit T}) :=
    Units.isOpen.preimage hA_cd.continuous
  have hx₀_unit : x₀ ∈ A ⁻¹' {T | IsUnit T} := by
    change IsUnit (A x₀); rw [hA_x₀]; exact isUnit_one
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen_unit x₀ hx₀_unit
  let δ : ℝ := r / 2
  have hδ : 0 < δ := half_pos hr
  have hball2 : ∀ x ∈ Metric.ball x₀ (2 * δ), IsUnit (A x) := fun x hx =>
    hball (by rw [Metric.mem_ball] at hx ⊢; dsimp only [δ] at hx; linarith)
  let Ainv : EuclideanSpace ℝ (Fin N) → (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :=
    fun x => Ring.inverse (A x)
  have hAinv_cd : ContDiffOn ℝ ∞ Ainv (Metric.ball x₀ (2 * δ)) := by
    intro x hx
    obtain ⟨U, hU⟩ := hball2 x hx
    have hinv_at : ContDiffAt ℝ ∞ Ring.inverse (A x) := by
      rw [← hU]; exact contDiffAt_ringInverse ℝ U
    exact (hinv_at.comp x hA_cd.contDiffAt).contDiffWithinAt
  have hAinv_eq : ∀ x ∈ Metric.ball x₀ (2 * δ),
      (A x).comp (Ainv x) = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) ∧
      (Ainv x).comp (A x) = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) := by
    intro x hx
    obtain ⟨U, hU⟩ := hball2 x hx
    refine ⟨?_, ?_⟩
    · change A x * Ring.inverse (A x) = 1
      rw [← hU, Ring.inverse_unit, Units.mul_inv]
    · change Ring.inverse (A x) * A x = 1
      rw [← hU, Ring.inverse_unit, Units.inv_mul]
  -- Independence of residual process along any q : ℕ → E_N from Z = u x₀
  refine ⟨δ, A, Ainv, hδ, hA_cd, hAinv_cd, hAinv_eq, ?_⟩
  intro q
  let X : ℕ → Ω → EuclideanSpace ℝ (Fin n) := fun m s => u (q m) s - A (q m) (Z s)
  let Y : Unit → Ω → EuclideanSpace ℝ (Fin n) := fun _ s => Z s
  have hXY_GP : IsGaussianProcess (Sum.elim X Y) μ := by
    refine IsGaussianProcess.of_isGaussianProcess hGP ?_
    rintro (m | ⟨⟩)
    · let I : Finset (EuclideanSpace ℝ (Fin N)) := {q m, x₀}
      let L : (I → EuclideanSpace ℝ (Fin n)) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I => EuclideanSpace ℝ (Fin n)) ⟨q m, by simp [I]⟩ -
          (A (q m)).comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I => EuclideanSpace ℝ (Fin n))
            ⟨x₀, by simp [I]⟩)
      exact ⟨I, L, fun s => by simp [X, Z, L]⟩
    · let I : Finset (EuclideanSpace ℝ (Fin N)) := {x₀}
      let L : (I → EuclideanSpace ℝ (Fin n)) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I => EuclideanSpace ℝ (Fin n)) ⟨x₀, by simp [I]⟩
      exact ⟨I, L, fun s => by simp [Y, Z, L]⟩
  have hX_meas : ∀ m, AEMeasurable (X m) μ := fun m =>
    ((hmeas (q m)).sub ((A (q m)).continuous.measurable.comp (hmeas x₀))).aemeasurable
  have hY_meas : ∀ _t : Unit, AEMeasurable (Y _t) μ := fun _ => (hmeas x₀).aemeasurable
  have hcov_zero : ∀ (m : ℕ) (_t : Unit) (a b : EuclideanSpace ℝ (Fin n)),
      cov[fun s => ⟪a, X m s⟫, fun s => ⟪b, Y _t s⟫; μ] = 0 := by
    intro m _ a b
    have hcoord_lp : ∀ (x : EuclideanSpace ℝ (Fin N)) (i : Fin n),
        MemLp (fun s => (u x s).ofLp i) 2 μ := by
      intro x i
      have hxG : HasGaussianLaw (u x) μ :=
        (hGP.hasGaussianLaw {x}).map_fun
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ({x} : Finset _) => EuclideanSpace ℝ (Fin n))
            ⟨x, Finset.mem_singleton_self x⟩)
      exact (hxG.map_fun ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).comp
        (eN : EuclideanSpace ℝ (Fin n) →L[ℝ] (Fin n → ℝ)))).memLp_two
    have hX_lp : ∀ i : Fin n, MemLp (fun s => (X m s).ofLp i) 2 μ := by
      intro i
      have hX_eq_i : (fun s => (X m s).ofLp i) =
          fun s => (u (q m) s).ofLp i - ∑ k : Fin n, Mmat (q m) i k * (Z s).ofLp k := by
        ext s; simp [X, hA_apply]
      rw [hX_eq_i]
      exact (hcoord_lp (q m) i).sub (MeasureTheory.memLp_finsetSum Finset.univ fun k _ => (hcoord_lp x₀ k).const_mul _)
    have hcoord_zero : ∀ i j : Fin n,
        cov[fun s => (X m s).ofLp i, fun s => (Z s).ofLp j; μ] = 0 := by
      intro i j
      have hX_eq_i : (fun s => (X m s).ofLp i) =
          fun s => (u (q m) s).ofLp i - ∑ k : Fin n, Mmat (q m) i k * (Z s).ofLp k := by
        ext s; simp [X, hA_apply]
      rw [hX_eq_i,
        covariance_fun_sub_left (hcoord_lp (q m) i)
          (MeasureTheory.memLp_finsetSum Finset.univ fun k _ => (hcoord_lp x₀ k).const_mul _) (hcoord_lp x₀ j),
        covariance_fun_sum_left (fun k => (hcoord_lp x₀ k).const_mul _) (hcoord_lp x₀ j)]
      have hsum_eq : (∑ k : Fin n, cov[fun s => Mmat (q m) i k * (Z s).ofLp k, fun s => (Z s).ofLp j; μ]) =
          (Mmat (q m) * S0) i j := by
        simp only [Matrix.mul_apply, S0, Matrix.of_apply]
        exact Finset.sum_congr rfl fun k _ => covariance_const_mul_left (Mmat (q m) i k)
      rw [hsum_eq]
      have hMS : Mmat (q m) * S0 = Cmat (q m) := by
        simp only [Mmat, Matrix.mul_assoc, hS_mul, Matrix.mul_one]
      rw [hMS]
      simp [Cmat, Z]
    have hinnerX : (fun s => ⟪a, X m s⟫) = fun s => ∑ i : Fin n, a.ofLp i * (X m s).ofLp i := by
      ext s; simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
    have hinnerY : (fun s => ⟪b, Y () s⟫) = fun s => ∑ j : Fin n, b.ofLp j * (Z s).ofLp j := by
      ext s; simp [Y, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
    rw [hinnerX, hinnerY,
      covariance_fun_sum_fun_sum (fun i => (hX_lp i).const_mul _) (fun j => (hcoord_lp x₀ j).const_mul _)]
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    rw [covariance_const_mul_left, covariance_const_mul_right, hcoord_zero i j, mul_zero, mul_zero]
  have hindep := hXY_GP.indepFun_of_covariance_inner hX_meas hY_meas hcov_zero
  exact hindep.comp measurable_id (measurable_pi_apply ())

/-! ### Module 4: Arzelà–Ascoli Compactness and Closure Measurability -/

/-- Openness of surjective continuous linear maps between finite-dimensional Euclidean spaces. -/
lemma isOpen_surjective_clm_euclidean {p q : ℕ} :
    IsOpen {L : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin q) | Function.Surjective L} := by
  rw [isOpen_iff_mem_nhds]
  intro L₀ hL₀
  choose v hv using fun i : Fin q => hL₀ (WithLp.toLp 2 (Pi.single i (1 : ℝ)))
  let eQ : EuclideanSpace ℝ (Fin q) ≃L[ℝ] (Fin q → ℝ) :=
    PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin q => ℝ)
  let R : EuclideanSpace ℝ (Fin q) →L[ℝ] EuclideanSpace ℝ (Fin p) :=
    ∑ i : Fin q, ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin q => ℝ) i).comp
      (eQ : EuclideanSpace ℝ (Fin q) →L[ℝ] (Fin q → ℝ))).smulRight (v i)
  have hLR : L₀.comp R = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin q)) := by
    ext y j
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, R,
      sum_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.proj_apply, map_sum, map_smul, hv, WithLp.ofLp_sum, Finset.sum_apply,
      WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, eQ,
      Pi.single_apply]
    simp
  have hcont : Continuous (fun L : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin q) => L.comp R) :=
    ((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin q))
      (EuclideanSpace ℝ (Fin p)) (EuclideanSpace ℝ (Fin q))).flip R).continuous
  have hopen : IsOpen ((fun L : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin q) => L.comp R) ⁻¹'
      {A | IsUnit A}) :=
    Units.isOpen.preimage hcont
  refine Filter.mem_of_superset (hopen.mem_nhds (by change IsUnit (L₀.comp R); rw [hLR]; exact isUnit_one)) ?_
  intro L hL
  obtain ⟨U, hU⟩ := hL
  intro y
  refine ⟨R (U.inv y), ?_⟩
  have hU' : (U : EuclideanSpace ℝ (Fin q) →L[ℝ] EuclideanSpace ℝ (Fin q)) = L.comp R := hU
  change (L.comp R) (U.inv y) = y
  rw [← hU']
  change (U.val * U.inv) y = y
  rw [U.val_inv]
  rfl

/-- Arzelà–Ascoli subsequence extraction for `C^1` maps on a compact convex closed ball
with uniformly bounded values and first derivatives. -/
lemma arzela_ascoli_subseq {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {x₀ : E} {r : ℝ} (_hr : 0 < r) {M : ℝ} (hM : 0 ≤ M)
    {f : ℕ → E → F}
    (hdiff : ∀ m, ∀ x ∈ Metric.closedBall x₀ r, DifferentiableAt ℝ (f m) x)
    (hval : ∀ m, ∀ x ∈ Metric.closedBall x₀ r, ‖f m x‖ ≤ M)
    (hder : ∀ m, ∀ x ∈ Metric.closedBall x₀ r, ‖fderiv ℝ (f m) x‖ ≤ M) :
    ∃ (g : E → F) (φ : ℕ → ℕ),
      StrictMono φ ∧ ContinuousOn g (Metric.closedBall x₀ r) ∧
      TendstoUniformlyOn (fun m => f (φ m)) g atTop (Metric.closedBall x₀ r) := by
  let K : Set E := Metric.closedBall x₀ r
  have hKconv : Convex ℝ K := convex_closedBall x₀ r
  have hKcomp : IsCompact K := isCompact_closedBall x₀ r
  have : CompactSpace K := isCompact_iff_compactSpace.mp hKcomp
  -- Uniform M-Lipschitzness of f m on K by Mean Value Theorem
  have hlip : ∀ m, ∀ x ∈ K, ∀ y ∈ K, ‖f m x - f m y‖ ≤ M * ‖x - y‖ := by
    intro m x hx y hy
    have hfd : ∀ z ∈ K, HasFDerivWithinAt (f m) (fderiv ℝ (f m) z) K z := fun z hz =>
      (hdiff m z hz).hasFDerivAt.hasFDerivWithinAt
    exact hKconv.norm_image_sub_le_of_norm_hasFDerivWithin_le hfd (hder m) hy hx
  have hcont_m : ∀ m, Continuous (fun x : K => f m x.1) := by
    intro m
    rw [Metric.continuous_iff]
    intro x ε hε
    refine ⟨ε / (M + 1), by positivity, fun y hy => ?_⟩
    rw [dist_eq_norm]
    calc ‖f m y.1 - f m x.1‖ ≤ M * ‖y.1 - x.1‖ := hlip m y.1 y.2 x.1 x.2
      _ ≤ (M + 1) * ‖y.1 - x.1‖ := by nlinarith [norm_nonneg (y.1 - x.1)]
      _ < (M + 1) * (ε / (M + 1)) := by
          have hy' : ‖y.1 - x.1‖ < ε / (M + 1) := by simpa [Subtype.dist_eq, dist_eq_norm] using hy
          exact mul_lt_mul_of_pos_left hy' (by linarith)
      _ = ε := mul_div_cancel₀ ε (by linarith)
  let b : ℕ → BoundedContinuousFunction K F := fun m =>
    BoundedContinuousFunction.ofNormedAddCommGroup (fun x : K => f m x.1) (hcont_m m) M (fun x => hval m x.1 x.2)
  let A : Set (BoundedContinuousFunction K F) := Set.range b
  have hs_comp : IsCompact (Metric.closedBall (0 : F) M) := isCompact_closedBall 0 M
  have hin_s : ∀ (h : BoundedContinuousFunction K F) (x : K), h ∈ A → h x ∈ Metric.closedBall (0 : F) M := by
    rintro _ x ⟨m, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hval m x.1 x.2
  have hequi : Equicontinuous ((↑) : A → K → F) := by
    intro x
    rw [Metric.equicontinuousAt_iff_right]
    intro ε hε
    filter_upwards [Metric.ball_mem_nhds x (by positivity : 0 < ε / (M + 1))] with y hy ⟨h, ⟨m, hm⟩⟩
    subst hm
    rw [dist_eq_norm]
    calc ‖f m x.1 - f m y.1‖ ≤ M * ‖x.1 - y.1‖ := hlip m x.1 x.2 y.1 y.2
      _ ≤ (M + 1) * ‖x.1 - y.1‖ := by nlinarith [norm_nonneg (x.1 - y.1)]
      _ < (M + 1) * (ε / (M + 1)) := by
          have hy' : ‖x.1 - y.1‖ < ε / (M + 1) := by
            rw [norm_sub_rev]
            simpa [Metric.mem_ball, Subtype.dist_eq, dist_eq_norm] using hy
          exact mul_lt_mul_of_pos_left hy' (by linarith)
      _ = ε := mul_div_cancel₀ ε (by linarith)
  have hcl_comp : IsCompact (closure A) :=
    BoundedContinuousFunction.arzela_ascoli (Metric.closedBall 0 M) hs_comp A hin_s hequi
  obtain ⟨b₀, _, φ, hφ_mono, hφ_tend⟩ :=
    hcl_comp.tendsto_subseq (fun m => subset_closure ⟨m, rfl⟩)
  classical
  let g : E → F := fun x => if hx : x ∈ K then b₀ ⟨x, hx⟩ else 0
  have hg_cont : ContinuousOn g K := by
    rw [continuousOn_iff_continuous_domRestrict]
    have heq : K.domRestrict g = fun x : K => b₀ x := by
      ext x; simp [Set.domRestrict, g, x.2]
    rw [heq]
    exact b₀.continuous
  have htend_unif : TendstoUniformlyOn (fun m => f (φ m)) g atTop K := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    rw [Metric.tendsto_atTop] at hφ_tend
    obtain ⟨N₀, hN₀⟩ := hφ_tend ε hε
    refine eventually_atTop.mpr ⟨N₀, fun m hm x hx => ?_⟩
    have hd := BoundedContinuousFunction.dist_coe_le_dist (f := b₀) (g := b (φ m)) ⟨x, hx⟩
    have hlt := hN₀ m hm
    rw [dist_comm] at hlt
    have hg_eq : g x = b₀ ⟨x, hx⟩ := dif_pos hx
    have hf_eq : f (φ m) x = b (φ m) ⟨x, hx⟩ := rfl
    rw [hg_eq, hf_eq]
    exact lt_of_le_of_lt hd hlt
  exact ⟨g, φ, hφ_mono, hg_cont, htend_unif⟩

/-- Precomposition of `TendstoUniformlyOn` by a subsequence tending to `atTop`. -/
lemma tendstoUniformlyOn_comp_subseq {E F : Type*} [PseudoMetricSpace F] {s : Set E}
    {f : ℕ → E → F} {g : E → F} (h : TendstoUniformlyOn f g atTop s)
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) :
    TendstoUniformlyOn (fun m => f (φ m)) g atTop s := by
  rw [Metric.tendstoUniformlyOn_iff] at h ⊢
  intro ε hε
  exact hφ.eventually (h ε hε)

/-- Compactness of `C^{k+1}` bounded balls: extracts a subsequence converging uniformly on `closedBall x₀ r`
to a `C^k` function `g` on `ball x₀ r`, with `fderiv` converging uniformly on `ball x₀ r` when `1 ≤ k`. -/
lemma contDiffOn_subseq_of_iteratedFDeriv_bdd {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {x₀ : E} {r : ℝ} (hr : 0 < r) {U₁ : Set E} (hU₁ : IsOpen U₁)
    (hKsub : Metric.closedBall x₀ r ⊆ U₁) {M : ℝ} (hM : 0 ≤ M) :
    ∀ (k : ℕ) {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
      (f : ℕ → E → F),
      (∀ m, ContDiffOn ℝ ((k + 1 : ℕ) : WithTop ℕ∞) (f m) U₁) →
      (∀ m, ∀ j ≤ k + 1, ∀ x ∈ Metric.closedBall x₀ r, ‖iteratedFDeriv ℝ j (f m) x‖ ≤ M) →
      ∃ (g : E → F) (φ : ℕ → ℕ),
        StrictMono φ ∧
        ContDiffOn ℝ (k : ℕ) g (Metric.ball x₀ r) ∧
        ContinuousOn g (Metric.closedBall x₀ r) ∧
        TendstoUniformlyOn (fun m => f (φ m)) g atTop (Metric.closedBall x₀ r) ∧
        (1 ≤ k → TendstoUniformlyOn (fun m => fderiv ℝ (f (φ m))) (fderiv ℝ g) atTop (Metric.ball x₀ r)) := by
  intro k
  induction k with
  | zero =>
    intro F _ _ _ f hf hbdd
    have hdiff : ∀ m, ∀ x ∈ Metric.closedBall x₀ r, DifferentiableAt ℝ (f m) x := fun m x hx =>
      ((hf m).contDiffAt (hU₁.mem_nhds (hKsub hx))).differentiableAt (by simp)
    have hval : ∀ m, ∀ x ∈ Metric.closedBall x₀ r, ‖f m x‖ ≤ M := fun m x hx => by
      simpa [norm_iteratedFDeriv_zero] using hbdd m 0 (Nat.zero_le _) x hx
    have hder : ∀ m, ∀ x ∈ Metric.closedBall x₀ r, ‖fderiv ℝ (f m) x‖ ≤ M := fun m x hx => by
      simpa [norm_iteratedFDeriv_one] using hbdd m 1 le_rfl x hx
    obtain ⟨g, φ, hφ, hg_cont, htend⟩ := arzela_ascoli_subseq hr hM hdiff hval hder
    refine ⟨g, φ, hφ, contDiffOn_zero.mpr (hg_cont.mono Metric.ball_subset_closedBall), hg_cont, htend,
      fun h => by omega⟩
  | succ k ih =>
    intro F _ _ _ f hf hbdd
    -- First extract a subsequence for f itself
    have hdiff : ∀ m, ∀ x ∈ Metric.closedBall x₀ r, DifferentiableAt ℝ (f m) x := fun m x hx =>
      ((hf m).contDiffAt (hU₁.mem_nhds (hKsub hx))).differentiableAt (by simp)
    have hval : ∀ m, ∀ x ∈ Metric.closedBall x₀ r, ‖f m x‖ ≤ M := fun m x hx => by
      simpa [norm_iteratedFDeriv_zero] using hbdd m 0 (Nat.zero_le _) x hx
    have hder : ∀ m, ∀ x ∈ Metric.closedBall x₀ r, ‖fderiv ℝ (f m) x‖ ≤ M := fun m x hx => by
      simpa [norm_iteratedFDeriv_one] using hbdd m 1 (by omega) x hx
    obtain ⟨g, φ₁, hφ₁, hg_cont, htend₁⟩ := arzela_ascoli_subseq hr hM hdiff hval hder
    -- Now apply IH to f' m = fderiv ℝ (f (φ₁ m)) : E → (E →L[ℝ] F)
    let f' : ℕ → E → (E →L[ℝ] F) := fun m => fderiv ℝ (f (φ₁ m))
    have hf'_cd : ∀ m, ContDiffOn ℝ ((k + 1 : ℕ) : WithTop ℕ∞) (f' m) U₁ := by
      intro m
      have h1 := (hf (φ₁ m)).fderivWithin hU₁.uniqueDiffOn (m := ((k + 1 : ℕ) : WithTop ℕ∞))
        (by norm_cast)
      refine h1.congr fun x hx => ?_
      exact (fderivWithin_of_isOpen hU₁ hx).symm
    have hf'_bdd : ∀ m, ∀ j ≤ k + 1, ∀ x ∈ Metric.closedBall x₀ r, ‖iteratedFDeriv ℝ j (f' m) x‖ ≤ M := by
      intro m j hj x hx
      rw [norm_iteratedFDeriv_fderiv]
      exact hbdd (φ₁ m) (j + 1) (by omega) x hx
    obtain ⟨g', φ₂, hφ₂, hg'_cd, _, htend₂, _⟩ := ih f' hf'_cd hf'_bdd
    let φ : ℕ → ℕ := φ₁ ∘ φ₂
    have hφ_mono : StrictMono φ := hφ₁.comp hφ₂
    have htend_f : TendstoUniformlyOn (fun m => f (φ m)) g atTop (Metric.closedBall x₀ r) :=
      tendstoUniformlyOn_comp_subseq htend₁ hφ₂.tendsto_atTop
    have htend_f' : TendstoUniformlyOn (fun m => fderiv ℝ (f (φ m))) g' atTop (Metric.ball x₀ r) :=
      htend₂.mono Metric.ball_subset_closedBall
    -- By UniformLimitsDeriv, HasFDerivAt g (g' x) x for all x ∈ ball x₀ r!
    have hg_fderiv : ∀ x ∈ Metric.ball x₀ r, HasFDerivAt g (g' x) x := by
      intro x hx
      refine hasFDerivAt_of_tendstoUniformlyOn (f := fun m => f (φ m)) Metric.isOpen_ball htend_f' ?_ ?_ hx
      · intro m y hy
        exact (hdiff (φ m) y (Metric.ball_subset_closedBall hy)).hasFDerivAt
      · intro y hy
        exact htend_f.tendsto_at (Metric.ball_subset_closedBall hy)
    have hg_cd : ContDiffOn ℝ ((k + 1 : ℕ) : WithTop ℕ∞) g (Metric.ball x₀ r) := by
      rw [Nat.cast_add, Nat.cast_one]
      refine contDiffOn_succ_of_fderiv_apply (fun x hx => (hg_fderiv x hx).differentiableAt.differentiableWithinAt)
        (fun h => by simp at h) (fun w => ?_)
      have heq : Set.EqOn (fun x => fderivWithin ℝ g (Metric.ball x₀ r) x w) (fun x => g' x w) (Metric.ball x₀ r) := by
        intro x hx
        dsimp only
        rw [fderivWithin_of_isOpen Metric.isOpen_ball hx, (hg_fderiv x hx).fderiv]
      exact ((ContinuousLinearMap.apply ℝ F w).contDiff.comp_contDiffOn hg'_cd).congr heq
    have htend_fderiv : TendstoUniformlyOn (fun m => fderiv ℝ (f (φ m))) (fderiv ℝ g) atTop (Metric.ball x₀ r) := by
      refine htend_f'.congr_right fun x hx => ?_
      exact (hg_fderiv x hx).fderiv.symm
    exact ⟨g, φ, hφ_mono, hg_cd, hg_cont, htend_f, fun _ => htend_fderiv⟩

/-- Helper: if `f_r → f` uniformly on `U` (open), `f` is continuous at `x_* ∈ U`, and `x_r → x_*`,
then `f_r (x_r) → f x_*`. -/
lemma tendsto_eval_of_tendstoUniformlyOn {E F : Type*}
    [PseudoMetricSpace E] [PseudoMetricSpace F]
    {U : Set E} (hU : IsOpen U) {f : ℕ → E → F} {g : E → F}
    (hunif : TendstoUniformlyOn f g atTop U)
    {x : ℕ → E} {x₀ : E} (hx₀ : x₀ ∈ U) (hx_tend : Tendsto x atTop (𝓝 x₀))
    (hg_cont : ContinuousAt g x₀) :
    Tendsto (fun r => f r (x r)) atTop (𝓝 (g x₀)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  rw [Metric.tendstoUniformlyOn_iff] at hunif
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hunif (ε / 2) (half_pos hε))
  have h1 : ∀ᶠ r in atTop, x r ∈ U := hx_tend.eventually (hU.mem_nhds hx₀)
  have h2 : ∀ᶠ r in atTop, dist (g (x r)) (g x₀) < ε / 2 :=
    (hg_cont.tendsto.comp hx_tend).eventually (Metric.ball_mem_nhds (g x₀) (half_pos hε))
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp (h1.and h2)
  refine ⟨max N₁ N₂, fun r hr => ?_⟩
  have hmem : x r ∈ U := (hN₂ r (le_of_max_le_right hr)).1
  have hd1 : dist (f r (x r)) (g (x r)) < ε / 2 := by
    rw [dist_comm]; exact hN₁ r (le_of_max_le_left hr) (x r) hmem
  have hd2 : dist (g (x r)) (g x₀) < ε / 2 := (hN₂ r (le_of_max_le_right hr)).2
  linarith [dist_triangle (f r (x r)) (g (x r)) (g x₀)]

/-- Joint continuity of `(L, v) ↦ L.flip v` for continuous linear maps. -/
lemma tendsto_clm_flip_apply {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {L : ℕ → E →L[ℝ] F →L[ℝ] G} {L₀ : E →L[ℝ] F →L[ℝ] G}
    {v : ℕ → F} {v₀ : F}
    (hL : Tendsto L atTop (𝓝 L₀)) (hv : Tendsto v atTop (𝓝 v₀)) :
    Tendsto (fun r => (L r).flip (v r)) atTop (𝓝 (L₀.flip v₀)) := by
  have hflip : Continuous (fun T : E →L[ℝ] F →L[ℝ] G => T.flip) :=
    (ContinuousLinearMap.flipₗᵢ ℝ E F G).continuous
  exact isBoundedBilinearMap_apply.continuous.continuousAt.tendsto.comp
    ((hflip.continuousAt.tendsto.comp hL).prodMk_nhds hv)

/-- Joint continuity of `(A, B) ↦ A.comp B` for continuous linear maps. -/
lemma tendsto_clm_comp {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {A : ℕ → F →L[ℝ] G} {A₀ : F →L[ℝ] G}
    {B : ℕ → E →L[ℝ] F} {B₀ : E →L[ℝ] F}
    (hA : Tendsto A atTop (𝓝 A₀)) (hB : Tendsto B atTop (𝓝 B₀)) :
    Tendsto (fun r => (A r).comp (B r)) atTop (𝓝 (A₀.comp B₀)) :=
  (ContinuousLinearMap.compL ℝ E F G).isBoundedBilinearMap.continuous.continuousAt.tendsto.comp
    (hA.prodMk_nhds hB)

/-- **Modules 4 & 5 Combined (Local Step)**: Given Sard on EuclideanSpace and the local smooth
decomposition + residual independence at `x₀`, almost surely `0` has no critical preimage in
`closedBall x₀ δ`. -/
lemma ae_regular_zero_on_closedBall {N n : ℕ} (hN : 0 < N) (_hn : 0 < n)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {u : EuclideanSpace ℝ (Fin N) → Ω → EuclideanSpace ℝ (Fin n)}
    (hmeas : ∀ x, Measurable (u x))
    (hsmooth : ∀ᵐ s ∂μ, ContDiff ℝ ∞ (fun x => u x s))
    (hac : ∀ x, (Measure.map (u x) μ).AbsolutelyContinuous volume)
    (hsard : ∀ (U : Set (EuclideanSpace ℝ (Fin N))), IsOpen U →
      ∀ (F : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin n)),
        ContDiffOn ℝ (N ^ 2 + 1 : ℕ) F U →
        volume (F '' {x ∈ U | ¬ Function.Surjective (fderiv ℝ F x)}) = 0)
    (x₀ : EuclideanSpace ℝ (Fin N))
    (δ : ℝ) (hδ : 0 < δ)
    (A Ainv : EuclideanSpace ℝ (Fin N) → (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)))
    (hA_cd : ContDiff ℝ ∞ A)
    (hAinv_cd : ContDiffOn ℝ ∞ Ainv (Metric.ball x₀ (2 * δ)))
    (hAinv_eq : ∀ x ∈ Metric.ball x₀ (2 * δ),
      (A x).comp (Ainv x) = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) ∧
      (Ainv x).comp (A x) = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)))
    (hindep_all : ∀ q : ℕ → EuclideanSpace ℝ (Fin N),
      IndepFun (fun s (m : ℕ) => u (q m) s - A (q m) (u x₀ s)) (u x₀) μ) :
    ∀ᵐ s ∂μ, ∀ x ∈ Metric.closedBall x₀ δ, u x s = 0 →
      ∃ D : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin n),
        HasFDerivAt (fun y => u y s) D x ∧ Function.Surjective D := by
  let U₁ : Set (EuclideanSpace ℝ (Fin N)) := Metric.ball x₀ (3 * δ / 2)
  let K' : Set (EuclideanSpace ℝ (Fin N)) := Metric.closedBall x₀ (5 * δ / 4)
  let U₂ : Set (EuclideanSpace ℝ (Fin N)) := Metric.ball x₀ (5 * δ / 4)
  let K : Set (EuclideanSpace ℝ (Fin N)) := Metric.closedBall x₀ δ
  have hU₁_open : IsOpen U₁ := Metric.isOpen_ball
  have hU₂_open : IsOpen U₂ := Metric.isOpen_ball
  have hK'_sub_U₁ : K' ⊆ U₁ := Metric.closedBall_subset_ball (by linarith)
  have hU₁_sub_2δ : U₁ ⊆ Metric.ball x₀ (2 * δ) := Metric.ball_subset_ball (by linarith)
  have hU₂_sub_K' : U₂ ⊆ K' := Metric.ball_subset_closedBall
  have hK_sub_U₂ : K ⊆ U₂ := Metric.closedBall_subset_ball (by linarith)
  have hU₂_sub_2δ : U₂ ⊆ Metric.ball x₀ (2 * δ) := (hU₂_sub_K'.trans hK'_sub_U₁).trans hU₁_sub_2δ
  -- Pick a countable dense sequence q : ℕ → E_N in U₁
  have hU₁_ne : Nonempty U₁ := ⟨⟨x₀, Metric.mem_ball_self (by linarith)⟩⟩
  obtain ⟨q_sub, hq_dense⟩ := TopologicalSpace.exists_dense_seq U₁
  let q : ℕ → EuclideanSpace ℝ (Fin N) := fun m => (q_sub m).1
  have hq_mem : ∀ m, q m ∈ U₁ := fun m => (q_sub m).2
  have hq_dense_U₂ : ∀ x ∈ U₂, x ∈ closure {w | ∃ m, q m ∈ U₂ ∧ q m = w} := by
    intro x hx
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp hU₂_open x hx
    let r' := min ε ρ
    have hr' : 0 < r' := lt_min hε hρ
    have hxU₁ : x ∈ U₁ := hK'_sub_U₁ (hU₂_sub_K' hx)
    have hmem_cl : (⟨x, hxU₁⟩ : U₁) ∈ closure (Set.range q_sub) := hq_dense ⟨x, hxU₁⟩
    rw [Metric.mem_closure_iff] at hmem_cl
    obtain ⟨⟨w, hwU₁⟩, ⟨m, hm⟩, hdist⟩ := hmem_cl r' hr'
    have hwm : q m = w := congr_arg Subtype.val hm
    have hdist' : dist x w < r' := hdist
    have hwU₂ : w ∈ U₂ := hball (by rw [Metric.mem_ball, dist_comm]; exact lt_of_lt_of_le hdist' (min_le_right _ _))
    exact ⟨w, ⟨m, hwm ▸ hwU₂, hwm⟩, lt_of_lt_of_le hdist' (min_le_left _ _)⟩
  -- Define residual process v and sampling map Φ
  let Z : Ω → EuclideanSpace ℝ (Fin n) := u x₀
  let v : EuclideanSpace ℝ (Fin N) → Ω → EuclideanSpace ℝ (Fin n) := fun x s => u x s - A x (Z s)
  let Φ : Ω → (ℕ → EuclideanSpace ℝ (Fin n)) := fun s m => v (q m) s
  have hindep : IndepFun Φ Z μ := hindep_all q
  have hΦ_meas : Measurable Φ := measurable_pi_lambda _ fun m =>
    (hmeas (q m)).sub ((A (q m)).continuous.measurable.comp (hmeas x₀))
  have hZ_meas : Measurable Z := hmeas x₀
  let k₀ : ℕ := N ^ 2 + 1
  have hk₀_ge2 : 2 ≤ k₀ := by
    have : 1 ≤ N ^ 2 := by nlinarith
    omega
  -- Define bad sets B_M ⊆ (ℕ → E_n) × E_n
  let B : ℕ → Set ((ℕ → EuclideanSpace ℝ (Fin n)) × EuclideanSpace ℝ (Fin n)) := fun M =>
    {p | ∃ g : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin n),
      ContDiffOn ℝ ((k₀ + 1 : ℕ) : WithTop ℕ∞) g U₁ ∧
      (∀ j ≤ k₀ + 1, ∀ x ∈ K', ‖iteratedFDeriv ℝ j g x‖ ≤ (M : ℝ)) ∧
      (∀ m, g (q m) = p.1 m) ∧
      ∃ x ∈ K, p.2 = -(Ainv x (g x)) ∧
        ¬ Function.Surjective (fderiv ℝ (fun w => -(Ainv w (g w))) x)}
  -- Key slice theorem: for every M and every y : ℕ → E_n, volume {z | (y, z) ∈ closure (B M)} = 0!
  have hslice_vol : ∀ (M : ℕ) (y : ℕ → EuclideanSpace ℝ (Fin n)),
      volume {z | (y, z) ∈ closure (B M)} = 0 := by
    intro M y
    -- Either y has a C^{k₀} extension g_y on U₂, or the slice is empty!
    by_cases hex : ∃ g : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin n),
        ContDiffOn ℝ (k₀ : ℕ) g U₂ ∧ ∀ m, q m ∈ U₂ → g (q m) = y m
    · classical
      let g_y := hex.choose
      have hgy_cd : ContDiffOn ℝ (k₀ : ℕ) g_y U₂ := hex.choose_spec.1
      have hgy_q : ∀ m, q m ∈ U₂ → g_y (q m) = y m := hex.choose_spec.2
      let F_y : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin n) := fun w => -(Ainv w (g_y w))
      have hFy_cd : ContDiffOn ℝ (k₀ : ℕ) F_y U₂ :=
        ((hAinv_cd.mono hU₂_sub_2δ).of_le (WithTop.coe_le_coe.mpr le_top)).clm_apply hgy_cd |>.neg
      have hsard_y : volume (F_y '' {x ∈ U₂ | ¬ Function.Surjective (fderiv ℝ F_y x)}) = 0 :=
        hsard U₂ hU₂_open F_y hFy_cd
      refine measure_mono_null ?_ hsard_y
      intro z hz
      -- (y, z) ∈ closure (B M); extract sequence in B M converging to (y, z)
      obtain ⟨p, hpB, hp_tend⟩ := mem_closure_iff_seq_limit.mp hz
      choose g hg_cd hg_bdd hg_q hx_ex using hpB
      choose x hxK hxz hx_crit using hx_ex
      -- Apply Arzelà–Ascoli C^{k₀+1} → C^{k₀} compactness on K' = closedBall x₀ (5*δ/4) ⊆ U₁
      obtain ⟨g₀, φ₁, hφ₁, hg₀_cd, hg₀_cont, htend_g, htend_dg⟩ :=
        contDiffOn_subseq_of_iteratedFDeriv_bdd (x₀ := x₀) (r := 5 * δ / 4) (by linarith)
          hU₁_open hK'_sub_U₁ (Nat.cast_nonneg M) k₀ g hg_cd hg_bdd
      -- Extract convergent subsequence of x (φ₁ r) ∈ K (compact!)
      obtain ⟨x_star, hx_star_K, φ₂, hφ₂, hx_tend⟩ :=
        (isCompact_closedBall x₀ δ).tendsto_subseq (fun r => hxK (φ₁ r))
      let φ : ℕ → ℕ := φ₁ ∘ φ₂
      have hφ_mono : StrictMono φ := hφ₁.comp hφ₂
      have hx_star_U₂ : x_star ∈ U₂ := hK_sub_U₂ hx_star_K
      have hx_star_2δ : x_star ∈ Metric.ball x₀ (2 * δ) := hU₂_sub_2δ hx_star_U₂
      have htend_g' : TendstoUniformlyOn (fun r => g (φ r)) g₀ atTop K' :=
        tendstoUniformlyOn_comp_subseq htend_g hφ₂.tendsto_atTop
      have htend_dg' : TendstoUniformlyOn (fun r => fderiv ℝ (g (φ r))) (fderiv ℝ g₀) atTop U₂ :=
        tendstoUniformlyOn_comp_subseq (htend_dg (by omega)) hφ₂.tendsto_atTop
      -- Show g₀ agrees with y on {q m ∈ U₂}, hence g₀ = g_y on U₂!
      have hg₀_q : ∀ m, q m ∈ U₂ → g₀ (q m) = y m := by
        intro m hqm
        have h1 : Tendsto (fun r => g (φ r) (q m)) atTop (𝓝 (g₀ (q m))) :=
          htend_g'.tendsto_at (hU₂_sub_K' hqm)
        have h2 : Tendsto (fun r => (p (φ r)).1 m) atTop (𝓝 (y m)) :=
          ((continuous_apply m).comp continuous_fst).continuousAt.tendsto.comp (hp_tend.comp hφ_mono.tendsto_atTop)
        have heq : (fun r => g (φ r) (q m)) = fun r => (p (φ r)).1 m := funext fun r => hg_q (φ r) m
        rw [heq] at h1
        exact tendsto_nhds_unique h1 h2
      have hg₀_eq_gy : Set.EqOn g₀ g_y U₂ := by
        intro w hw
        have hcl := hq_dense_U₂ w hw
        -- Both g₀ and g_y are continuous at w and agree on {q m ∈ U₂}
        have hcont0 : ContinuousAt g₀ w := hg₀_cd.continuousOn.continuousAt (hU₂_open.mem_nhds hw)
        have hconty : ContinuousAt g_y w := hgy_cd.continuousOn.continuousAt (hU₂_open.mem_nhds hw)
        by_contra hne
        have hpos : 0 < dist (g₀ w) (g_y w) := dist_pos.mpr hne
        let ε := dist (g₀ w) (g_y w) / 2
        have hε : 0 < ε := half_pos hpos
        obtain ⟨δ₁, hδ₁, hb₁⟩ := Metric.continuousAt_iff.mp hcont0 ε hε
        obtain ⟨δ₂, hδ₂, hb₂⟩ := Metric.continuousAt_iff.mp hconty ε hε
        obtain ⟨u', ⟨m, hqmU₂, rfl⟩, hdu'⟩ := Metric.mem_closure_iff.mp hcl (min δ₁ δ₂) (lt_min hδ₁ hδ₂)
        have hd1 : dist (g₀ (q m)) (g₀ w) < ε := hb₁ (by rw [dist_comm]; exact lt_of_lt_of_le hdu' (min_le_left _ _))
        have hd2 : dist (g_y (q m)) (g_y w) < ε := hb₂ (by rw [dist_comm]; exact lt_of_lt_of_le hdu' (min_le_right _ _))
        rw [hg₀_q m hqmU₂] at hd1
        rw [hgy_q m hqmU₂] at hd2
        rw [dist_comm] at hd1
        dsimp only [ε] at hd1 hd2
        linarith [dist_triangle (g₀ w) (y m) (g_y w)]
      -- Show z = F_y x_star
      have hgx_tend : Tendsto (fun r => g (φ r) (x (φ r))) atTop (𝓝 (g₀ x_star)) :=
        tendsto_eval_of_tendstoUniformlyOn hU₂_open (htend_g'.mono hU₂_sub_K') hx_star_U₂ hx_tend
          (hg₀_cd.continuousOn.continuousAt (hU₂_open.mem_nhds hx_star_U₂))
      have hAinv_cont_x : ContinuousAt Ainv x_star :=
        hAinv_cd.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds hx_star_2δ)
      have hz_lim : Tendsto (fun r => -(Ainv (x (φ r)) (g (φ r) (x (φ r))))) atTop (𝓝 (-(Ainv x_star (g₀ x_star)))) := by
        have h1 : Tendsto (fun r => (Ainv (x (φ r)), g (φ r) (x (φ r)))) atTop (𝓝 (Ainv x_star, g₀ x_star)) :=
          (hAinv_cont_x.tendsto.comp hx_tend).prodMk_nhds hgx_tend
        exact (continuous_neg.comp (isBoundedBilinearMap_apply.continuous)).continuousAt.tendsto.comp h1
      have hz_tend : Tendsto (fun r => (p (φ r)).2) atTop (𝓝 z) :=
        continuous_snd.continuousAt.tendsto.comp (hp_tend.comp hφ_mono.tendsto_atTop)
      have hz_eq_seq : (fun r => (p (φ r)).2) = fun r => -(Ainv (x (φ r)) (g (φ r) (x (φ r)))) :=
        funext fun r => hxz (φ r)
      rw [hz_eq_seq] at hz_tend
      have hz_eq : z = F_y x_star := by
        have h1 := tendsto_nhds_unique hz_tend hz_lim
        simpa [F_y, hg₀_eq_gy hx_star_U₂] using h1
      -- Show ¬ Surjective (fderiv ℝ F_y x_star) by closedness of non-surjective CLMs!
      have hdgx_tend : Tendsto (fun r => fderiv ℝ (g (φ r)) (x (φ r))) atTop (𝓝 (fderiv ℝ g₀ x_star)) := by
        refine tendsto_eval_of_tendstoUniformlyOn hU₂_open htend_dg' hx_star_U₂ hx_tend ?_
        have hcd1 : ContDiffOn ℝ (1 : ℕ) g₀ U₂ := hg₀_cd.of_le (by exact_mod_cast (by omega : 1 ≤ k₀))
        exact (hcd1.continuousOn_fderiv_of_isOpen hU₂_open le_rfl).continuousAt (hU₂_open.mem_nhds hx_star_U₂)
      have hdAinv_cont : ContinuousAt (fderiv ℝ Ainv) x_star := by
        have h1 : ContDiffOn ℝ (1 : ℕ) Ainv (Metric.ball x₀ (2 * δ)) :=
          hAinv_cd.of_le (WithTop.coe_le_coe.mpr le_top)
        exact (h1.continuousOn_fderiv_of_isOpen Metric.isOpen_ball le_rfl).continuousAt
          (Metric.isOpen_ball.mem_nhds hx_star_2δ)
      -- Formula for fderiv of w ↦ -(Ainv w (h w)) at any w ∈ U₂
      have hfderiv_formula : ∀ (h : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin n)) (w : EuclideanSpace ℝ (Fin N)),
          w ∈ U₂ → DifferentiableAt ℝ h w →
          fderiv ℝ (fun t => -(Ainv t (h t))) w =
            -((Ainv w).comp (fderiv ℝ h w) + (fderiv ℝ Ainv w).flip (h w)) := by
        intro h w hw hdiff_h
        have hdiff_Ainv : DifferentiableAt ℝ Ainv w :=
          (hAinv_cd.contDiffAt (Metric.isOpen_ball.mem_nhds (hU₂_sub_2δ hw))).differentiableAt (by simp)
        have hclm : HasFDerivAt (fun t => -(Ainv t (h t)))
            (-((Ainv w).comp (fderiv ℝ h w) + (fderiv ℝ Ainv w).flip (h w))) w :=
          (hdiff_Ainv.hasFDerivAt.clm_apply hdiff_h.hasFDerivAt).neg
        exact hclm.fderiv
      have hdF_tend : Tendsto (fun r => fderiv ℝ (fun w => -(Ainv w (g (φ r) w))) (x (φ r)))
          atTop (𝓝 (fderiv ℝ (fun w => -(Ainv w (g₀ w))) x_star)) := by
        have heq_r : ∀ r, fderiv ℝ (fun w => -(Ainv w (g (φ r) w))) (x (φ r)) =
            -((Ainv (x (φ r))).comp (fderiv ℝ (g (φ r)) (x (φ r))) +
              (fderiv ℝ Ainv (x (φ r))).flip (g (φ r) (x (φ r)))) := by
          intro r
          have hxU₂ : x (φ r) ∈ U₂ := hK_sub_U₂ (hxK (φ r))
          have hd : DifferentiableAt ℝ (g (φ r)) (x (φ r)) :=
            ((hg_cd (φ r)).contDiffAt (hU₁_open.mem_nhds (hK'_sub_U₁ (hU₂_sub_K' hxU₂)))).differentiableAt
              (by simp)
          exact hfderiv_formula (g (φ r)) (x (φ r)) hxU₂ hd
        have heq_0 : fderiv ℝ (fun w => -(Ainv w (g₀ w))) x_star =
            -((Ainv x_star).comp (fderiv ℝ g₀ x_star) + (fderiv ℝ Ainv x_star).flip (g₀ x_star)) := by
          have hk₀_ne : ((k₀ : ℕ) : WithTop ℕ∞) ≠ 0 := by
            have : k₀ ≠ 0 := by omega
            exact_mod_cast this
          have hd : DifferentiableAt ℝ g₀ x_star :=
            (hg₀_cd.contDiffAt (hU₂_open.mem_nhds hx_star_U₂)).differentiableAt hk₀_ne
          exact hfderiv_formula g₀ x_star hx_star_U₂ hd
        simp_rw [heq_r, heq_0]
        refine Tendsto.neg (Tendsto.add ?_ ?_)
        · exact tendsto_clm_comp (hAinv_cont_x.tendsto.comp hx_tend) hdgx_tend
        · exact tendsto_clm_flip_apply (hdAinv_cont.tendsto.comp hx_tend) hgx_tend
      have hcrit_g₀ : ¬ Function.Surjective (fderiv ℝ (fun w => -(Ainv w (g₀ w))) x_star) :=
        isOpen_surjective_clm_euclidean.isClosed_compl.mem_of_tendsto hdF_tend
          (Eventually.of_forall fun r => hx_crit (φ r))
      have hfderiv_eq_Fy : fderiv ℝ (fun w => -(Ainv w (g₀ w))) x_star = fderiv ℝ F_y x_star := by
        refine Filter.EventuallyEq.fderiv_eq ?_
        filter_upwards [hU₂_open.mem_nhds hx_star_U₂] with w hw
        simp [F_y, hg₀_eq_gy hw]
      rw [hfderiv_eq_Fy] at hcrit_g₀
      exact ⟨x_star, ⟨hx_star_U₂, hcrit_g₀⟩, hz_eq.symm⟩
    · -- No C^{k₀} extension of y on U₂ exists, so the slice is empty!
      have hemp : {z | (y, z) ∈ closure (B M)} = ∅ := by
        ext z
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        intro hz
        obtain ⟨p, hpB, hp_tend⟩ := mem_closure_iff_seq_limit.mp hz
        choose g hg_cd hg_bdd hg_q _ using hpB
        obtain ⟨g₀, φ₁, hφ₁, hg₀_cd, _, htend_g, _⟩ :=
          contDiffOn_subseq_of_iteratedFDeriv_bdd (x₀ := x₀) (r := 5 * δ / 4) (by linarith)
            hU₁_open hK'_sub_U₁ (Nat.cast_nonneg M) k₀ g hg_cd hg_bdd
        refine hex ⟨g₀, hg₀_cd, fun m hqm => ?_⟩
        have h1 : Tendsto (fun r => g (φ₁ r) (q m)) atTop (𝓝 (g₀ (q m))) :=
          htend_g.tendsto_at (hU₂_sub_K' hqm)
        have h2 : Tendsto (fun r => (p (φ₁ r)).1 m) atTop (𝓝 (y m)) :=
          ((continuous_apply m).comp continuous_fst).continuousAt.tendsto.comp (hp_tend.comp hφ₁.tendsto_atTop)
        have heq : (fun r => g (φ₁ r) (q m)) = fun r => (p (φ₁ r)).1 m := funext fun r => hg_q (φ₁ r) m
        rw [heq] at h1
        exact tendsto_nhds_unique h1 h2
      rw [hemp, measure_empty]
  -- Tonelli on (μ.map Φ).prod (μ.map Z) for every M : ℕ!
  have hmeas_BM : ∀ M : ℕ, μ ((fun s => (Φ s, Z s)) ⁻¹' closure (B M)) = 0 := by
    intro M
    have hcl_meas : MeasurableSet (closure (B M)) := isClosed_closure.measurableSet
    have hmap_prod : Measure.map (fun s => (Φ s, Z s)) μ = (Measure.map Φ μ).prod (Measure.map Z μ) :=
      hindep.map_prod_eq_prod_map_map hΦ_meas.aemeasurable hZ_meas.aemeasurable
    have h1 : μ ((fun s => (Φ s, Z s)) ⁻¹' closure (B M)) =
        ((Measure.map Φ μ).prod (Measure.map Z μ)) (closure (B M)) := by
      rw [← hmap_prod, Measure.map_apply (hΦ_meas.prodMk hZ_meas) hcl_meas]
    rw [h1, Measure.prod_apply hcl_meas]
    refine (lintegral_eq_zero_iff (measurable_measure_prodMk_left hcl_meas)).mpr ?_
    refine Eventually.of_forall fun y => ?_
    exact hac x₀ (hslice_vol M y)
  -- Union over M : ℕ has measure 0
  have hunion_null : μ (⋃ M : ℕ, (fun s => (Φ s, Z s)) ⁻¹' closure (B M)) = 0 :=
    measure_iUnion_null hmeas_BM
  have hae_not_B : ∀ᵐ s ∂μ, ∀ M : ℕ, (Φ s, Z s) ∉ closure (B M) := by
    rw [ae_iff]
    refine measure_mono_null ?_ hunion_null
    intro s hs
    simp only [Set.mem_ofPred_eq, not_forall, not_not] at hs
    obtain ⟨M, hM⟩ := hs
    exact Set.mem_iUnion.mpr ⟨M, hM⟩
  -- Finally, combine with hsmooth!
  filter_upwards [hsmooth, hae_not_B] with s hs_smooth hs_notB
  intro x hxK hux0
  have hdiff_u : DifferentiableAt ℝ (fun y => u y s) x :=
    hs_smooth.contDiffAt.differentiableAt (by simp)
  refine ⟨fderiv ℝ (fun y => u y s) x, hdiff_u.hasFDerivAt, ?_⟩
  by_contra hnsurj
  -- Since v(·, s) is C^∞ on E_N, it is bounded with all derivatives ≤ k₀ + 1 on compact K'
  have hv_cd : ContDiff ℝ ∞ (fun y => v y s) :=
    hs_smooth.sub (hA_cd.clm_apply contDiff_const)
  have hbdd_j : ∀ j ≤ k₀ + 1, ∃ C : ℝ, ∀ y ∈ K', ‖iteratedFDeriv ℝ j (fun w => v w s) y‖ ≤ C := by
    intro j _
    have hcont : Continuous (fun y => ‖iteratedFDeriv ℝ j (fun w => v w s) y‖) :=
      ((hv_cd.of_le (WithTop.coe_le_coe.mpr le_top)).continuous_iteratedFDeriv
        (m := j) le_rfl).norm
    obtain ⟨C, hC⟩ := (isCompact_closedBall x₀ (5 * δ / 4)).exists_bound_of_continuousOn hcont.continuousOn
    exact ⟨C, fun y hy => by simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using hC y hy⟩
  choose C hC using hbdd_j
  let Cmax : ℝ := ∑ j ∈ Finset.range (k₀ + 2), if hj : j ≤ k₀ + 1 then max (C j hj) 0 else 0
  obtain ⟨M, hM⟩ := exists_nat_ge Cmax
  have hbdd_M : ∀ j ≤ k₀ + 1, ∀ y ∈ K', ‖iteratedFDeriv ℝ j (fun w => v w s) y‖ ≤ (M : ℝ) := by
    intro j hj y hy
    have h1 : ‖iteratedFDeriv ℝ j (fun w => v w s) y‖ ≤ max (C j hj) 0 :=
      (hC j hj y hy).trans (le_max_left _ _)
    have h2 : max (C j hj) 0 ≤ Cmax := by
      have hmem : j ∈ Finset.range (k₀ + 2) := Finset.mem_range.mpr (by omega)
      have hsum := Finset.single_le_sum (f := fun i => if hi : i ≤ k₀ + 1 then max (C i hi) 0 else 0)
        (fun i _ => by split_ifs <;> positivity) hmem
      simpa [Cmax, hj] using hsum
    exact (h1.trans h2).trans hM
  -- Show (Φ s, Z s) ∈ B M ⊆ closure (B M) → contradiction with hs_notB M!
  have hx_2δ : x ∈ Metric.ball x₀ (2 * δ) := hU₂_sub_2δ (hK_sub_U₂ hxK)
  have hZs_eq : Z s = -(Ainv x (v x s)) := by
    have hvx : v x s = -(A x (Z s)) := by simp [v, hux0]
    rw [hvx, map_neg, neg_neg]
    have hcomp := congr_arg (fun T => T (Z s)) (hAinv_eq x hx_2δ).2
    simpa using hcomp.symm
  have hcrit_F : ¬ Function.Surjective (fderiv ℝ (fun w => -(Ainv w (v w s))) x) := by
    intro hsurj_F
    apply hnsurj
    -- On ball x₀ (2 * δ), u w s = A w (Z s - (-(Ainv w (v w s))))!
    let F_s : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin n) := fun w => -(Ainv w (v w s))
    have hev_eq : (fun w => u w s) =ᶠ[𝓝 x] fun w => A w (Z s - F_s w) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hx_2δ] with w hw
      have hcomp := congr_arg (fun T => T (v w s)) (hAinv_eq w hw).1
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hcomp
      simp only [F_s, sub_neg_eq_add, map_add, hcomp, v, add_sub_cancel]
    have hdiff_F : DifferentiableAt ℝ F_s x :=
      ((hAinv_cd.contDiffAt (Metric.isOpen_ball.mem_nhds hx_2δ)).clm_apply hv_cd.contDiffAt).neg.differentiableAt (by simp)
    have hdiff_sub : HasFDerivAt (fun w => Z s - F_s w) (-(fderiv ℝ F_s x)) x := by
      have h0 : HasFDerivAt (fun w => Z s + (-F_s w)) (-(fderiv ℝ F_s x)) x :=
        (hdiff_F.hasFDerivAt.neg).const_add (Z s)
      simpa only [sub_eq_add_neg] using h0
    have hclm := (hA_cd.contDiffAt.differentiableAt (by simp)).hasFDerivAt.clm_apply hdiff_sub
    have hterm0 : (fderiv ℝ A x).flip (Z s - F_s x) = 0 := by
      have : Z s - F_s x = 0 := sub_eq_zero.mpr hZs_eq
      rw [this, map_zero]
    rw [hterm0, add_zero] at hclm
    have hfderiv_u : fderiv ℝ (fun w => u w s) x = (A x).comp (-(fderiv ℝ F_s x)) :=
      (hev_eq.fderiv_eq).trans hclm.fderiv
    rw [hfderiv_u]
    intro y
    obtain ⟨w, hw⟩ := hsurj_F (-(Ainv x y))
    refine ⟨w, ?_⟩
    simp only [ContinuousLinearMap.comp_apply, neg_apply, F_s, hw, neg_neg]
    exact congr_arg (fun T => T y) (hAinv_eq x hx_2δ).1
  have hinB : (Φ s, Z s) ∈ B M :=
    ⟨fun w => v w s, hv_cd.contDiffOn.of_le (WithTop.coe_le_coe.mpr le_top), hbdd_M, fun m => rfl,
      x, hxK, hZs_eq, hcrit_F⟩
  exact hs_notB M (subset_closure hinB)

/-- **Lindelöf Globalization**: If around every `x₀ : E_N` there is a closed ball on which `0` is a.s.
a regular value of `u`, then `0` is a.s. a regular value of `u` globally on `E_N`. -/
lemma ae_regular_zero_global {N n : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {u : EuclideanSpace ℝ (Fin N) → Ω → EuclideanSpace ℝ (Fin n)}
    (hloc : ∀ x₀ : EuclideanSpace ℝ (Fin N), ∃ δ > 0,
      ∀ᵐ s ∂μ, ∀ x ∈ Metric.closedBall x₀ δ, u x s = 0 →
        ∃ D : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin n),
          HasFDerivAt (fun y => u y s) D x ∧ Function.Surjective D) :
    ∀ᵐ s ∂μ, ∀ x : EuclideanSpace ℝ (Fin N), u x s = 0 →
      ∃ D : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin n),
        HasFDerivAt (fun y => u y s) D x ∧ Function.Surjective D := by
  choose δ hδ_pos hδ_ae using hloc
  obtain ⟨T, hTcnt, hTcov⟩ := TopologicalSpace.isOpen_iUnion_countable
    (fun x₀ : EuclideanSpace ℝ (Fin N) => Metric.ball x₀ (δ x₀)) (fun _ => Metric.isOpen_ball)
  have : Countable T := hTcnt
  have hae_T : ∀ᵐ s ∂μ, ∀ x₀ : T, ∀ x ∈ Metric.closedBall x₀.1 (δ x₀.1), u x s = 0 →
      ∃ D : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin n),
        HasFDerivAt (fun y => u y s) D x ∧ Function.Surjective D :=
    ae_all_iff.mpr fun x₀ => hδ_ae x₀.1
  filter_upwards [hae_T] with s hs x hux0
  have hxU : x ∈ ⋃ x₀ : EuclideanSpace ℝ (Fin N), Metric.ball x₀ (δ x₀) :=
    Set.mem_iUnion.mpr ⟨x, Metric.mem_ball_self (hδ_pos x)⟩
  rw [← hTcov] at hxU
  obtain ⟨x₀, hx₀T, hx_ball⟩ := Set.mem_iUnion₂.mp hxU
  exact hs ⟨x₀, hx₀T⟩ x (Metric.ball_subset_closedBall hx_ball) hux0

end MO178350

theorem OMA.solution : type_of% @OMA.S_mo_178350.main := by
  intro N n hN hn _ Ω _ μ _ u hmeas hGP hsmooth hac
  refine MO178350.ae_regular_zero_global fun x₀ => ?_
  obtain ⟨δ, A, Ainv, hδ, hA_cd, hAinv_cd, hAinv_eq, hindep_all⟩ :=
    MO178350.exists_smooth_decomp_and_indep hmeas hGP hsmooth hac x₀
  refine ⟨δ, hδ, MO178350.ae_regular_zero_on_closedBall hN hn hmeas hsmooth hac ?_ x₀ δ hδ
    A Ainv hA_cd hAinv_cd hAinv_eq hindep_all⟩
  intro U hU F hF
  exact MO178350.sard_volume_zero_euclidean hn hU hF
