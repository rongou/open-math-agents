import OMAReductions.R_arxiv_1909_09275_R1_H2_R1_H1_R1

-- Step arxiv-1909.09275.R1.H2.R1.H1.R1.H1: hypothesis H1 of reduction arxiv-1909.09275.R1.H2.R1.H1.R1
-- Credit: @dr-jun

namespace OMA.P_arxiv_1909_09275_R1_H2_R1_H1_R1_H1

open OMA.S_arxiv_1909_09275
open Metric Set

private lemma poly3_isClosed : IsClosed (poly 3) :=
  ((Set.finite_range fun j : Fin 3 => vtx 3 j).isCompact_convexHull (𝕜 := ℝ)).isClosed

private lemma bdry3_nonempty : Nonempty (bdry 3) := by
  have hsub : poly 3 ⊆ closedBall (0 : ℂ) 1 := by
    unfold poly
    refine convexHull_min ?_ (convex_closedBall (0 : ℂ) 1)
    rintro z ⟨j, rfl⟩
    simp [vtx, mem_closedBall, dist_zero_right, Complex.norm_exp, Complex.mul_re,
      Complex.mul_im]
  have hmem : (1 : ℂ) ∈ poly 3 := by
    refine subset_convexHull ℝ _ ⟨(0 : Fin 3), ?_⟩
    simp [vtx]
  have hproper : poly 3 ≠ univ := by
    intro heq
    have htwo : (2 : ℂ) ∈ poly 3 := heq ▸ mem_univ _
    have h := hsub htwo
    norm_num [mem_closedBall, dist_zero_right] at h
  obtain ⟨b, hb⟩ := (nonempty_frontier_iff (s := poly 3)).mpr ⟨⟨(1 : ℂ), hmem⟩, hproper⟩
  exact ⟨⟨b, hb⟩⟩

private lemma norm_sub_le_D3 [Nonempty (bdry 3)] (x y : Pt 3) :
    ‖(x.1 : ℂ) - y.1‖ ≤ D 3 x y := by
  by_cases h : x.2 = y.2
  · simp [D, h]
  · simp only [D, h, ite_false]
    refine le_ciInf fun b => ?_
    simpa only [dist_eq_norm] using dist_triangle (x.1 : ℂ) (b : ℂ) (y.1 : ℂ)

private lemma mem_interior_of_mem_poly_not_bdry {z : ℂ}
    (hz : z ∈ poly 3) (hb : z ∉ bdry 3) : z ∈ interior (poly 3) := by
  by_contra hni
  apply hb
  exact ⟨poly3_isClosed.closure_eq.symm ▸ hz, hni⟩

private lemma D3_ge_of_ball [Nonempty (bdry 3)] {x y : Pt 3} {ρ : ℝ}
    (hball : ball (x.1 : ℂ) ρ ⊆ interior (poly 3)) (hsheet : x.2 ≠ y.2) :
    ρ ≤ D 3 x y := by
  simp only [D, if_neg hsheet]
  refine le_ciInf fun b => ?_
  have hb_not_int : (b : ℂ) ∉ interior (poly 3) := b.2.2
  have hb_not_ball : (b : ℂ) ∉ ball (x.1 : ℂ) ρ := fun h => hb_not_int (hball h)
  rw [mem_ball, not_lt, dist_comm, dist_eq_norm] at hb_not_ball
  have hnn : 0 ≤ ‖(b : ℂ) - y.1‖ := norm_nonneg _
  linarith

private lemma sheet_const_on_Ioo [Nonempty (bdry 3)] (γ : ℝ → Pt 3) {r t₁ t₂ : ℝ}
    (hr : 0 < r) (hloc : ∀ s t : ℝ, |s - t| ≤ r → D 3 (γ s) (γ t) = |s - t|)
    (hfree : ∀ t : ℝ, t₁ < t → t < t₂ → ((γ t).1 : ℂ) ∉ bdry 3)
    {s t : ℝ} (hs : s ∈ Ioo t₁ t₂) (ht : t ∈ Ioo t₁ t₂) :
    (γ s).2 = (γ t).2 := by
  let A : Set ℝ := {u ∈ Ioo t₁ t₂ | (γ u).2 = (γ s).2}
  let B : Set ℝ := {u ∈ Ioo t₁ t₂ | (γ u).2 ≠ (γ s).2}
  have local_const : ∀ u ∈ Ioo t₁ t₂,
      ∃ η > 0, ball u η ⊆ Ioo t₁ t₂ ∧ ∀ v ∈ ball u η, (γ v).2 = (γ u).2 := by
    intro u hu
    have hint : ((γ u).1 : ℂ) ∈ interior (poly 3) :=
      mem_interior_of_mem_poly_not_bdry (γ u).1.2 (hfree u hu.1 hu.2)
    obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hint)
    have hball' : ball ((γ u).1 : ℂ) ρ ⊆ interior (poly 3) := hball
    let η := min (min r (ρ / 2)) (min (u - t₁) (t₂ - u))
    have hη : 0 < η := by
      have : 0 < u - t₁ := sub_pos.mpr hu.1
      have : 0 < t₂ - u := sub_pos.mpr hu.2
      positivity
    refine ⟨η, hη, fun v hv => ?_, fun v hv => ?_⟩
    · rw [mem_ball, Real.dist_eq, abs_lt] at hv
      have h1 : η ≤ u - t₁ := (min_le_right _ _).trans (min_le_left _ _)
      have h2 : η ≤ t₂ - u := (min_le_right _ _).trans (min_le_right _ _)
      exact ⟨by linarith, by linarith⟩
    · rw [mem_ball, Real.dist_eq] at hv
      have hle_r : |u - v| ≤ r := by
        rw [abs_sub_comm]
        exact hv.le.trans ((min_le_left _ _).trans (min_le_left _ _))
      have hlt_rho : D 3 (γ u) (γ v) < ρ := by
        rw [hloc u v hle_r, abs_sub_comm]
        have hlt : |v - u| < ρ / 2 :=
          hv.trans_le ((min_le_left _ _).trans (min_le_right _ _))
        linarith
      by_contra hne
      have hge := D3_ge_of_ball hball' (fun h => hne h.symm)
      linarith
  have hA : IsOpen A := by
    rw [Metric.isOpen_iff]
    intro u hu
    obtain ⟨η, hη, hIoo, hsh⟩ := local_const u hu.1
    refine ⟨η, hη, fun v hv => ⟨hIoo hv, (hsh v hv).trans hu.2⟩⟩
  have hB : IsOpen B := by
    rw [Metric.isOpen_iff]
    intro u hu
    obtain ⟨η, hη, hIoo, hsh⟩ := local_const u hu.1
    refine ⟨η, hη, fun v hv => ⟨hIoo hv, ?_⟩⟩
    rw [hsh v hv]
    exact hu.2
  have hsub : Ioo t₁ t₂ ⊆ A ∪ B := by
    intro u hu
    by_cases h : (γ u).2 = (γ s).2
    · exact Or.inl ⟨hu, h⟩
    · exact Or.inr ⟨hu, h⟩
  by_contra hne
  obtain ⟨w, -, hwA, hwB⟩ := isPreconnected_Ioo A B hA hB hsub
    ⟨s, hs, hs, rfl⟩ ⟨t, ht, ht, fun h => hne h.symm⟩
  exact hwB.2 hwA.2

private lemma eq_scaled_of_norm_add_eq {v w : ℂ} (hnorm : ‖v + w‖ = ‖v‖ + ‖w‖) :
    ‖w‖ • v = ‖v‖ • w := by
  have hsq : ‖v + w‖ ^ 2 = (‖v‖ + ‖w‖) ^ 2 := congrArg (· ^ 2) hnorm
  have hnv : ‖v‖ ^ 2 = v.re ^ 2 + v.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hnw : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hnvw : ‖v + w‖ ^ 2 = (v.re + w.re) ^ 2 + (v.im + w.im) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im]
    ring
  have hdot : v.re * w.re + v.im * w.im = ‖v‖ * ‖w‖ := by nlinarith
  have hre : (‖w‖ * v.re - ‖v‖ * w.re) ^ 2 + (‖w‖ * v.im - ‖v‖ * w.im) ^ 2 = 0 := by
    nlinarith
  have hre0 : ‖w‖ * v.re - ‖v‖ * w.re = 0 := by nlinarith
  have him0 : ‖w‖ * v.im - ‖v‖ * w.im = 0 := by nlinarith
  apply Complex.ext
  · simp only [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
    linarith
  · simp only [Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
    linarith

private lemma convex_midpoint_mem_interior {s : Set ℂ} (hs : Convex ℝ s)
    {x y : ℂ} (hx : x ∈ s) (hy : y ∈ interior s) :
    (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y ∈ interior s := by
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hy)
  have hball' : ball y ρ ⊆ s := hball
  refine mem_interior.mpr ⟨ball ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) (ρ / 2), ?_,
    isOpen_ball, mem_ball_self (by positivity)⟩
  intro w hw
  rw [mem_ball, dist_eq_norm] at hw
  let y' : ℂ := (2 : ℝ) • w - x
  have hy'dist : dist y' y < ρ := by
    rw [dist_eq_norm]
    have heq : y' - y = (2 : ℝ) • (w - ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y)) := by
      dsimp [y']
      apply Complex.ext <;> simp <;> ring
    rw [heq, norm_smul, Real.norm_of_nonneg (by positivity)]
    linarith
  have hy' : y' ∈ s := hball' (mem_ball.mpr hy'dist)
  have hw_eq : w = (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y' := by
    dsimp [y']
    apply Complex.ext <;> simp <;> ring
  rw [hw_eq]
  exact hs hx hy' (by norm_num) (by norm_num) (by norm_num)

private lemma midpoint_not_bdry {c x y : ℂ} (hc : c ∈ bdry 3) (hx : x ∈ poly 3)
    (hy : y ∈ interior (poly 3)) (hvec : c - x = y - c) : False := by
  have hmid : c = (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y := by
    have h2 : (2 : ℝ) • c = x + y := by
      apply Complex.ext
      · have hre := congrArg Complex.re hvec
        simp only [Complex.sub_re, Complex.smul_re, smul_eq_mul, Complex.add_re] at hre ⊢
        linarith
      · have him := congrArg Complex.im hvec
        simp only [Complex.sub_im, Complex.smul_im, smul_eq_mul, Complex.add_im] at him ⊢
        linarith
    calc
      c = (1 / 2 : ℝ) • ((2 : ℝ) • c) := by rw [smul_smul]; norm_num
      _ = (1 / 2 : ℝ) • (x + y) := by rw [h2]
      _ = (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y := smul_add _ _ _
  exact hc.2 (hmid ▸ convex_midpoint_mem_interior (convex_convexHull ℝ _) hx hy)

private lemma bool_eq_of_ne_of_ne {x y s : Bool} (hx : x ≠ s) (hy : y ≠ s) : x = y := by
  cases x <;> cases y <;> cases s <;> simp_all

end OMA.P_arxiv_1909_09275_R1_H2_R1_H1_R1_H1

open OMA.S_arxiv_1909_09275
open OMA.P_arxiv_1909_09275_R1_H2_R1_H1_R1_H1
open Metric Set

theorem OMA.solution : OMA.R_arxiv_1909_09275_R1_H2_R1_H1_R1.H1 := by
  intro γ r hr hloc t₁ t₂ ht₁₂ hb₁ hb₂ hfree δ hδ
  have : Nonempty (bdry 3) := bdry3_nonempty
  let z : ℝ → ℂ := fun t => (γ t).1
  have hmid : (t₁ + t₂) / 2 ∈ Ioo t₁ t₂ := ⟨by linarith, by linarith⟩
  let σ : Bool := (γ ((t₁ + t₂) / 2)).2
  have hsheet : ∀ t ∈ Ioo t₁ t₂, (γ t).2 = σ := fun t ht =>
    (sheet_const_on_Ioo γ hr hloc hfree hmid ht).symm
  have same_sheet_dist : ∀ s ∈ Ioo t₁ t₂, ∀ t ∈ Ioo t₁ t₂, |s - t| ≤ r →
      ‖z s - z t‖ = |s - t| := by
    intro s hs t ht hst
    have hD := hloc s t hst
    rw [D, if_pos ((hsheet s hs).trans (hsheet t ht).symm)] at hD
    exact hD
  obtain ⟨n, hn⟩ := exists_nat_gt ((t₂ - t₁) / (r / 2))
  let N : ℕ := n + 3
  have hN3 : 3 ≤ N := by omega
  have hNpos : (0 : ℝ) < N := by positivity
  let h : ℝ := (t₂ - t₁) / N
  have hhpos : 0 < h := div_pos (sub_pos.mpr ht₁₂) hNpos
  have h2h : 2 * h ≤ r := by
    have hlt : (t₂ - t₁) / (r / 2) < N := by
      have : (n : ℝ) + 1 ≤ N := by exact_mod_cast (by omega : n + 1 ≤ n + 3)
      linarith
    have h1 : t₂ - t₁ < N * (r / 2) := (div_lt_iff₀ (by positivity)).mp hlt
    have : 2 * ((t₂ - t₁) / N) < r := by
      rw [mul_div_assoc', div_lt_iff₀ hNpos]
      linarith
    exact this.le
  let p : ℕ → ℝ := fun k => t₁ + k * h
  have hp_mem : ∀ k : ℕ, 1 ≤ k → k < N → p k ∈ Ioo t₁ t₂ := by
    intro k hk1 hkN
    have hk1R : (1 : ℝ) ≤ k := by exact_mod_cast hk1
    have hkNR : (k : ℝ) < N := by exact_mod_cast hkN
    refine ⟨by dsimp [p]; nlinarith, ?_⟩
    dsimp [p]
    have hNh : (N : ℝ) * h = t₂ - t₁ := mul_div_cancel₀ _ hNpos.ne'
    nlinarith
  have htriple : ∀ u v w : ℝ, u ∈ Ioo t₁ t₂ → v ∈ Ioo t₁ t₂ → w ∈ Ioo t₁ t₂ →
      u < v → v < w → w - u ≤ r →
      (w - v) • (z v - z u) = (v - u) • (z w - z v) := by
    intro u v w hu hv hw huv hvw hwu
    have huvr : |v - u| ≤ r := by rw [abs_of_pos (sub_pos.mpr huv)]; linarith
    have hvwr : |w - v| ≤ r := by rw [abs_of_pos (sub_pos.mpr hvw)]; linarith
    have huwr : |w - u| ≤ r := by rw [abs_of_pos (sub_pos.mpr (huv.trans hvw))]; linarith
    have d1 : ‖z v - z u‖ = v - u := by
      simpa [abs_of_pos (sub_pos.mpr huv)] using same_sheet_dist v hv u hu huvr
    have d2 : ‖z w - z v‖ = w - v := by
      simpa [abs_of_pos (sub_pos.mpr hvw)] using same_sheet_dist w hw v hv hvwr
    have d3 : ‖z w - z u‖ = w - u := by
      simpa [abs_of_pos (sub_pos.mpr (huv.trans hvw))] using same_sheet_dist w hw u hu huwr
    have heq : (z v - z u) + (z w - z v) = z w - z u := by ring
    have hnorm : ‖(z v - z u) + (z w - z v)‖ = ‖z v - z u‖ + ‖z w - z v‖ := by
      rw [heq, d1, d2, d3]; ring
    simpa [d1, d2] using eq_scaled_of_norm_add_eq hnorm
  let d : ℂ := z (p 2) - z (p 1)
  have hd_norm : ‖d‖ = h := by
    have hp21 : p 2 - p 1 = h := by dsimp [p]; push_cast; ring
    have hle : |p 2 - p 1| ≤ r := by rw [hp21, abs_of_pos hhpos]; linarith
    have := same_sheet_dist (p 2) (hp_mem 2 (by omega) (by omega)) (p 1) (hp_mem 1 (by omega) (by omega)) hle
    simpa [d, hp21, abs_of_pos hhpos] using this
  have hstep_mid : ∀ k : ℕ, 1 ≤ k → k + 1 < N → z (p (k + 1)) - z (p k) = d := by
    intro k hk1 hkN
    induction k, hk1 using Nat.le_induction with
    | base => rfl
    | succ k hk1 ih =>
      have hk_lt : k + 1 < N := by omega
      have hprev := ih hk_lt
      have h1 := hp_mem k hk1 (by omega)
      have h2 := hp_mem (k + 1) (by omega) (by omega)
      have h3 := hp_mem (k + 2) (by omega) hkN
      have h12 : p k < p (k + 1) := by dsimp [p]; push_cast; linarith
      have h23 : p (k + 1) < p (k + 2) := by dsimp [p]; push_cast; linarith
      have hdiff1 : p (k + 1) - p k = h := by dsimp [p]; push_cast; ring
      have hdiff2 : p (k + 2) - p (k + 1) = h := by dsimp [p]; push_cast; ring
      have hdiff13 : p (k + 2) - p k ≤ r := by dsimp [p]; push_cast; linarith
      have htr := htriple (p k) (p (k + 1)) (p (k + 2)) h1 h2 h3 h12 h23 hdiff13
      rw [hdiff1, hdiff2] at htr
      have hcancel := (smul_right_inj hhpos.ne').mp htr
      exact hcancel.symm.trans hprev
  have hleft_seg : ∀ t : ℝ, t₁ < t → t < p 1 → z (p 1) - z t = ((p 1 - t) / h) • d := by
    intro t ht1 htp1
    have htIoo : t ∈ Ioo t₁ t₂ :=
      ⟨ht1, htp1.trans (hp_mem 1 (by omega) (by omega)).2⟩
    have hp21 : p 2 - p 1 = h := by dsimp [p]; push_cast; ring
    have htr := htriple t (p 1) (p 2) htIoo (hp_mem 1 (by omega) (by omega))
      (hp_mem 2 (by omega) (by omega)) htp1 (by dsimp [p]; push_cast; linarith)
      (by dsimp [p]; linarith)
    rw [hp21] at htr
    change h • (z (p 1) - z t) = (p 1 - t) • d at htr
    calc
      z (p 1) - z t = h⁻¹ • (h • (z (p 1) - z t)) := by rw [smul_smul, inv_mul_cancel₀ hhpos.ne', one_smul]
      _ = h⁻¹ • ((p 1 - t) • d) := by rw [htr]
      _ = ((p 1 - t) / h) • d := by rw [smul_smul, div_eq_inv_mul]
  have hleft_end : z (p 1) - z t₁ = d := by
    have hsmall : ∀ η : ℝ, 0 < η → η < min h r → ‖(z (p 1) - z t₁) - d‖ ≤ 2 * η := by
      intro η hη hηm
      have hηh : η < h := hηm.trans_le (min_le_left _ _)
      have hηr : η < r := hηm.trans_le (min_le_right _ _)
      have ht1η : t₁ < t₁ + η := by linarith
      have htp1 : t₁ + η < p 1 := by dsimp [p]; push_cast; linarith
      have hs := hleft_seg (t₁ + η) ht1η htp1
      have hp1_sub : p 1 - (t₁ + η) = h - η := by dsimp [p]; push_cast; ring
      rw [hp1_sub] at hs
      have hid : (z (p 1) - z t₁) - d = (z (t₁ + η) - z t₁) - (η / h) • d := by
        have h1 : d - ((h - η) / h) • d = (η / h) • d := by
          calc
            d - ((h - η) / h) • d = (1 - (h - η) / h) • d := by rw [sub_smul, one_smul]
            _ = (η / h) • d := by
              congr 1; field_simp; ring
        calc
          (z (p 1) - z t₁) - d = (z (t₁ + η) - z t₁) - (d - (z (p 1) - z (t₁ + η))) := by ring
          _ = (z (t₁ + η) - z t₁) - (η / h) • d := by rw [hs, h1]
      rw [hid]
      have hbound1 : ‖z (t₁ + η) - z t₁‖ ≤ η := by
        have hle : |t₁ + η - t₁| ≤ r := by rw [add_sub_cancel_left, abs_of_pos hη]; exact hηr.le
        have := (norm_sub_le_D3 (γ (t₁ + η)) (γ t₁)).trans_eq (hloc (t₁ + η) t₁ hle)
        simpa [z, add_sub_cancel_left, abs_of_pos hη] using this
      have hbound2 : ‖(η / h) • d‖ = η := by
        rw [norm_smul, Real.norm_of_nonneg (div_pos hη hhpos).le, hd_norm, div_mul_cancel₀ _ hhpos.ne']
      calc
        ‖(z (t₁ + η) - z t₁) - (η / h) • d‖ ≤ ‖z (t₁ + η) - z t₁‖ + ‖(η / h) • d‖ := norm_sub_le _ _
        _ ≤ η + η := add_le_add hbound1 hbound2.le
        _ = 2 * η := by ring
    by_contra hne
    have hpos : 0 < ‖(z (p 1) - z t₁) - d‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    let η := min (min (h / 2) (r / 2)) (‖(z (p 1) - z t₁) - d‖ / 4)
    have hη : 0 < η := by positivity
    have hηm : η < min h r := by
      have h1 : η ≤ h / 2 := (min_le_left _ _).trans (min_le_left _ _)
      have h2 : η ≤ r / 2 := (min_le_left _ _).trans (min_le_right _ _)
      exact lt_min (by linarith) (by linarith)
    have hbad := hsmall η hη hηm
    have h3 : η ≤ ‖(z (p 1) - z t₁) - d‖ / 4 := min_le_right _ _
    linarith
  have hright_seg : ∀ t : ℝ, p (N - 1) < t → t < t₂ → z t - z (p (N - 1)) = ((t - p (N - 1)) / h) • d := by
    intro t hpNt ht2
    have htIoo : t ∈ Ioo t₁ t₂ :=
      ⟨(hp_mem (N - 1) (by omega) (by omega)).1.trans hpNt, ht2⟩
    have hpN2 : p (N - 2) ∈ Ioo t₁ t₂ := hp_mem (N - 2) (by omega) (by omega)
    have hpN1 : p (N - 1) ∈ Ioo t₁ t₂ := hp_mem (N - 1) (by omega) (by omega)
    have h12 : p (N - 2) < p (N - 1) := by
      dsimp [p]
      have : ((N - 2 : ℕ) : ℝ) + 1 = ((N - 1 : ℕ) : ℝ) := by
        exact_mod_cast (show N - 2 + 1 = N - 1 by omega)
      nlinarith
    have hdiff12 : p (N - 1) - p (N - 2) = h := by
      dsimp [p]
      have : ((N - 2 : ℕ) : ℝ) + 1 = ((N - 1 : ℕ) : ℝ) := by
        exact_mod_cast (show N - 2 + 1 = N - 1 by omega)
      nlinarith
    have ht_sub : t - p (N - 2) ≤ r := by
      have hpN_eq : p (N - 2) = t₂ - 2 * h := by
        dsimp [p]
        have hNh : (N : ℝ) * h = t₂ - t₁ := mul_div_cancel₀ _ hNpos.ne'
        have : ((N - 2 : ℕ) : ℝ) + 2 = (N : ℝ) := by exact_mod_cast (show N - 2 + 2 = N by omega)
        nlinarith
      linarith
    have htr := htriple (p (N - 2)) (p (N - 1)) t hpN2 hpN1 htIoo h12 hpNt ht_sub
    have hmid_d : z (p (N - 1)) - z (p (N - 2)) = d := by
      have := hstep_mid (N - 2) (by omega) (by omega)
      simpa only [show N - 2 + 1 = N - 1 by omega] using this
    rw [hdiff12, hmid_d] at htr
    calc
      z t - z (p (N - 1)) = h⁻¹ • (h • (z t - z (p (N - 1)))) := by
        rw [smul_smul, inv_mul_cancel₀ hhpos.ne', one_smul]
      _ = h⁻¹ • ((t - p (N - 1)) • d) := by rw [← htr]
      _ = ((t - p (N - 1)) / h) • d := by rw [smul_smul, div_eq_inv_mul]
  have hright_end : z t₂ - z (p (N - 1)) = d := by
    have hsmall : ∀ η : ℝ, 0 < η → η < min h r → ‖(z t₂ - z (p (N - 1))) - d‖ ≤ 2 * η := by
      intro η hη hηm
      have hηh : η < h := hηm.trans_le (min_le_left _ _)
      have hηr : η < r := hηm.trans_le (min_le_right _ _)
      have hpN1_eq : p (N - 1) = t₂ - h := by
        dsimp [p]
        have hNh : (N : ℝ) * h = t₂ - t₁ := mul_div_cancel₀ _ hNpos.ne'
        have : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by exact_mod_cast (show N - 1 + 1 = N by omega)
        nlinarith
      have hpNt : p (N - 1) < t₂ - η := by linarith
      have ht2 : t₂ - η < t₂ := by linarith
      have hs := hright_seg (t₂ - η) hpNt ht2
      have hsub : t₂ - η - p (N - 1) = h - η := by linarith
      rw [hsub] at hs
      have hid : (z t₂ - z (p (N - 1))) - d = (z t₂ - z (t₂ - η)) - (η / h) • d := by
        have h1 : d - ((h - η) / h) • d = (η / h) • d := by
          calc
            d - ((h - η) / h) • d = (1 - (h - η) / h) • d := by rw [sub_smul, one_smul]
            _ = (η / h) • d := by congr 1; field_simp; ring
        calc
          (z t₂ - z (p (N - 1))) - d = (z t₂ - z (t₂ - η)) - (d - (z (t₂ - η) - z (p (N - 1)))) := by ring
          _ = (z t₂ - z (t₂ - η)) - (η / h) • d := by rw [hs, h1]
      rw [hid]
      have hbound1 : ‖z t₂ - z (t₂ - η)‖ ≤ η := by
        have hle : |t₂ - (t₂ - η)| ≤ r := by
          rw [show t₂ - (t₂ - η) = η by ring, abs_of_pos hη]; exact hηr.le
        have := (norm_sub_le_D3 (γ t₂) (γ (t₂ - η))).trans_eq (hloc t₂ (t₂ - η) hle)
        simpa [z, show t₂ - (t₂ - η) = η by ring, abs_of_pos hη] using this
      have hbound2 : ‖(η / h) • d‖ = η := by
        rw [norm_smul, Real.norm_of_nonneg (div_pos hη hhpos).le, hd_norm, div_mul_cancel₀ _ hhpos.ne']
      calc
        ‖(z t₂ - z (t₂ - η)) - (η / h) • d‖ ≤ ‖z t₂ - z (t₂ - η)‖ + ‖(η / h) • d‖ := norm_sub_le _ _
        _ ≤ η + η := add_le_add hbound1 hbound2.le
        _ = 2 * η := by ring
    by_contra hne
    have hpos : 0 < ‖(z t₂ - z (p (N - 1))) - d‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    let η := min (min (h / 2) (r / 2)) (‖(z t₂ - z (p (N - 1))) - d‖ / 4)
    have hη : 0 < η := by positivity
    have hηm : η < min h r := by
      have h1 : η ≤ h / 2 := (min_le_left _ _).trans (min_le_left _ _)
      have h2 : η ≤ r / 2 := (min_le_left _ _).trans (min_le_right _ _)
      exact lt_min (by linarith) (by linarith)
    have hbad := hsmall η hη hηm
    have h3 : η ≤ ‖(z t₂ - z (p (N - 1))) - d‖ / 4 := min_le_right _ _
    linarith
  have hall_steps : ∀ k : ℕ, k < N → z (p (k + 1)) - z (p k) = d := by
    intro k hk
    by_cases hk0 : k = 0
    · subst hk0
      simpa only [p, Nat.cast_zero, zero_mul, add_zero] using hleft_end
    by_cases hklast : k = N - 1
    · subst hklast
      have hpN : p (N - 1 + 1) = t₂ := by
        dsimp [p]
        have hNh : (N : ℝ) * h = t₂ - t₁ := mul_div_cancel₀ _ hNpos.ne'
        have : ((N - 1 + 1 : ℕ) : ℝ) = (N : ℝ) := by exact_mod_cast (show N - 1 + 1 = N by omega)
        rw [this, hNh]; ring
      rw [hpN]
      exact hright_end
    exact hstep_mid k (by omega) (by omega)
  have hchord : z t₂ - z t₁ = (N : ℝ) • d := by
    have hp0 : p 0 = t₁ := by simp [p]
    have hpN : p N = t₂ := by
      dsimp [p]
      rw [mul_div_cancel₀ _ hNpos.ne']
      ring
    calc
      z t₂ - z t₁ = z (p N) - z (p 0) := by rw [hp0, hpN]
      _ = ∑ k ∈ Finset.range N, (z (p (k + 1)) - z (p k)) := by
        rw [Finset.sum_range_sub (fun k => z (p k))]
      _ = ∑ _k ∈ Finset.range N, d := Finset.sum_congr rfl (fun k hk => hall_steps k (Finset.mem_range.mp hk))
      _ = (N : ℝ) • d := by simp [Finset.sum_const, nsmul_eq_mul, Complex.real_smul]
  have hchord_norm : ‖z t₂ - z t₁‖ = t₂ - t₁ := by
    rw [hchord, norm_smul, Real.norm_of_nonneg hNpos.le, hd_norm, mul_div_cancel₀ _ hNpos.ne']
  let ε : ℝ := min (min (r / 4) (δ / 4)) (h / 2)
  have hεpos : 0 < ε := by positivity
  have hεr : 2 * ε ≤ r := by
    have : ε ≤ r / 4 := (min_le_left _ _).trans (min_le_left _ _)
    linarith
  have hεδ : 2 * ε ≤ δ := by
    have : ε ≤ δ / 4 := (min_le_left _ _).trans (min_le_right _ _)
    linarith
  have hεh : ε ≤ h / 2 := min_le_right _ _
  have hε_t12 : 2 * ε < t₂ - t₁ := by
    have hNh : (N : ℝ) * h = t₂ - t₁ := mul_div_cancel₀ _ hNpos.ne'
    have h3N : (3 : ℝ) ≤ N := by exact_mod_cast hN3
    nlinarith
  let a := t₁ - ε
  let b := t₂ + ε
  have ht1ε_mem : t₁ + ε ∈ Ioo t₁ t₂ := ⟨by linarith, by linarith⟩
  have ht2ε_mem : t₂ - ε ∈ Ioo t₁ t₂ := ⟨by linarith, by linarith⟩
  have hz_t1ε : z (t₁ + ε) - z t₁ = (ε / h) • d := by
    have htp1 : t₁ + ε < p 1 := by dsimp [p]; push_cast; linarith
    have hs := hleft_seg (t₁ + ε) ht1ε_mem.1 htp1
    have hsub : p 1 - (t₁ + ε) = h - ε := by dsimp [p]; push_cast; ring
    rw [hsub] at hs
    calc
      z (t₁ + ε) - z t₁ = (z (p 1) - z t₁) - (z (p 1) - z (t₁ + ε)) := by ring
      _ = d - ((h - ε) / h) • d := by rw [hleft_end, hs]
      _ = (1 - (h - ε) / h) • d := by rw [sub_smul, one_smul]
      _ = (ε / h) • d := by congr 1; field_simp; ring
  have hz_t2ε : z t₂ - z (t₂ - ε) = (ε / h) • d := by
    have hpN1_eq : p (N - 1) = t₂ - h := by
      dsimp [p]
      have hNh : (N : ℝ) * h = t₂ - t₁ := mul_div_cancel₀ _ hNpos.ne'
      have : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by exact_mod_cast (show N - 1 + 1 = N by omega)
      nlinarith
    have hpNt : p (N - 1) < t₂ - ε := by linarith
    have hs := hright_seg (t₂ - ε) hpNt ht2ε_mem.2
    have hsub : t₂ - ε - p (N - 1) = h - ε := by linarith
    rw [hsub] at hs
    calc
      z t₂ - z (t₂ - ε) = (z t₂ - z (p (N - 1))) - (z (t₂ - ε) - z (p (N - 1))) := by ring
      _ = d - ((h - ε) / h) • d := by rw [hright_end, hs]
      _ = (1 - (h - ε) / h) • d := by rw [sub_smul, one_smul]
      _ = (ε / h) • d := by congr 1; field_simp; ring
  have hz_t1ε_norm : ‖z (t₁ + ε) - z t₁‖ = ε := by
    rw [hz_t1ε, norm_smul, Real.norm_of_nonneg (div_pos hεpos hhpos).le, hd_norm,
      div_mul_cancel₀ _ hhpos.ne']
  have hz_t2ε_norm : ‖z t₂ - z (t₂ - ε)‖ = ε := by
    rw [hz_t2ε, norm_smul, Real.norm_of_nonneg (div_pos hεpos hhpos).le, hd_norm,
      div_mul_cancel₀ _ hhpos.ne']
  have ha_sheet : (γ a).2 ≠ σ := by
    intro ha_eq
    have hD_at : D 3 (γ a) (γ (t₁ + ε)) = 2 * ε := by
      have hle : |a - (t₁ + ε)| ≤ r := by
        rw [show a - (t₁ + ε) = -(2 * ε) by dsimp [a]; ring, abs_neg, abs_of_pos (by linarith)]
        exact hεr
      rw [hloc a (t₁ + ε) hle, show a - (t₁ + ε) = -(2 * ε) by dsimp [a]; ring, abs_neg,
        abs_of_pos (by linarith)]
    have hnorm_at : ‖z (t₁ + ε) - z a‖ = 2 * ε := by
      rw [norm_sub_rev]
      simpa only [D, ha_eq, hsheet (t₁ + ε) ht1ε_mem, ite_true] using hD_at
    have hnorm_t1a : ‖z t₁ - z a‖ ≤ ε := by
      have hle : |t₁ - a| ≤ r := by
        rw [show t₁ - a = ε by dsimp [a]; ring, abs_of_pos hεpos]; linarith
      have := (norm_sub_le_D3 (γ t₁) (γ a)).trans_eq (hloc t₁ a hle)
      simpa [z, show t₁ - a = ε by dsimp [a]; ring, abs_of_pos hεpos] using this
    have htri : 2 * ε ≤ ‖z (t₁ + ε) - z t₁‖ + ‖z t₁ - z a‖ := by
      rw [← hnorm_at]
      simpa only [sub_add_sub_cancel] using norm_add_le (z (t₁ + ε) - z t₁) (z t₁ - z a)
    have heq_t1a : ‖z t₁ - z a‖ = ε := by linarith
    have heq_sum : ‖(z (t₁ + ε) - z t₁) + (z t₁ - z a)‖ = ‖z (t₁ + ε) - z t₁‖ + ‖z t₁ - z a‖ := by
      rw [sub_add_sub_cancel, hnorm_at, hz_t1ε_norm, heq_t1a]; ring
    have hsc := eq_scaled_of_norm_add_eq heq_sum
    rw [heq_t1a, hz_t1ε_norm] at hsc
    have hvec := (smul_right_inj hεpos.ne').mp hsc
    have hint1 : z (t₁ + ε) ∈ interior (poly 3) :=
      mem_interior_of_mem_poly_not_bdry (γ (t₁ + ε)).1.2 (hfree (t₁ + ε) ht1ε_mem.1 ht1ε_mem.2)
    exact midpoint_not_bdry hb₁ (γ a).1.2 hint1 hvec.symm
  have hb_sheet : (γ b).2 ≠ σ := by
    intro hb_eq
    have hD_tb : D 3 (γ (t₂ - ε)) (γ b) = 2 * ε := by
      have hle : |(t₂ - ε) - b| ≤ r := by
        rw [show (t₂ - ε) - b = -(2 * ε) by dsimp [b]; ring, abs_neg, abs_of_pos (by linarith)]
        exact hεr
      rw [hloc (t₂ - ε) b hle, show (t₂ - ε) - b = -(2 * ε) by dsimp [b]; ring, abs_neg,
        abs_of_pos (by linarith)]
    have hnorm_tb : ‖z b - z (t₂ - ε)‖ = 2 * ε := by
      rw [norm_sub_rev]
      simpa only [D, hsheet (t₂ - ε) ht2ε_mem, hb_eq, ite_true] using hD_tb
    have hnorm_bt2 : ‖z b - z t₂‖ ≤ ε := by
      have hle : |b - t₂| ≤ r := by
        rw [show b - t₂ = ε by dsimp [b]; ring, abs_of_pos hεpos]; linarith
      have := (norm_sub_le_D3 (γ b) (γ t₂)).trans_eq (hloc b t₂ hle)
      simpa [z, show b - t₂ = ε by dsimp [b]; ring, abs_of_pos hεpos] using this
    have htri : 2 * ε ≤ ‖z b - z t₂‖ + ‖z t₂ - z (t₂ - ε)‖ := by
      rw [← hnorm_tb]
      simpa only [sub_add_sub_cancel] using norm_add_le (z b - z t₂) (z t₂ - z (t₂ - ε))
    have heq_bt2 : ‖z b - z t₂‖ = ε := by linarith
    have heq_sum : ‖(z b - z t₂) + (z t₂ - z (t₂ - ε))‖ = ‖z b - z t₂‖ + ‖z t₂ - z (t₂ - ε)‖ := by
      rw [sub_add_sub_cancel, hnorm_tb, hz_t2ε_norm, heq_bt2]; ring
    have hsc := eq_scaled_of_norm_add_eq heq_sum
    rw [heq_bt2, hz_t2ε_norm] at hsc
    have hvec := (smul_right_inj hεpos.ne').mp hsc
    have hint2 : z (t₂ - ε) ∈ interior (poly 3) :=
      mem_interior_of_mem_poly_not_bdry (γ (t₂ - ε)).1.2 (hfree (t₂ - ε) ht2ε_mem.1 ht2ε_mem.2)
    exact midpoint_not_bdry hb₂ (γ b).1.2 hint2
      (by rw [← neg_inj, neg_sub, neg_sub]; exact hvec)
  have hab_same : (γ b).2 = (γ a).2 := bool_eq_of_ne_of_ne hb_sheet ha_sheet
  refine ⟨a, b, by dsimp [a]; linarith, by dsimp [b]; linarith,
    by dsimp [a, b]; linarith, ?_⟩
  rw [D, if_pos hab_same]
  have hbt2 : ‖z b - z t₂‖ ≤ ε := by
    have hle : |b - t₂| ≤ r := by
      rw [show b - t₂ = ε by dsimp [b]; ring, abs_of_pos hεpos]; linarith
    have := (norm_sub_le_D3 (γ b) (γ t₂)).trans_eq (hloc b t₂ hle)
    simpa [z, show b - t₂ = ε by dsimp [b]; ring, abs_of_pos hεpos] using this
  have ht1a : ‖z t₁ - z a‖ ≤ ε := by
    have hle : |t₁ - a| ≤ r := by
      rw [show t₁ - a = ε by dsimp [a]; ring, abs_of_pos hεpos]; linarith
    have := (norm_sub_le_D3 (γ t₁) (γ a)).trans_eq (hloc t₁ a hle)
    simpa [z, show t₁ - a = ε by dsimp [a]; ring, abs_of_pos hεpos] using this
  have htri1 : ‖z b - z a‖ ≤ ‖z b - z t₂‖ + ‖z t₂ - z a‖ := by
    simpa only [sub_add_sub_cancel] using norm_add_le (z b - z t₂) (z t₂ - z a)
  have htri2 : ‖z t₂ - z a‖ ≤ ‖z t₂ - z t₁‖ + ‖z t₁ - z a‖ := by
    simpa only [sub_add_sub_cancel] using norm_add_le (z t₂ - z t₁) (z t₁ - z a)
  by_contra hnot
  have hnot : b - a ≤ ‖z b - z a‖ := not_lt.mp hnot
  have hba_eq : b - a = t₂ - t₁ + 2 * ε := by dsimp [a, b]; ring
  have heq_t1a : ‖z t₁ - z a‖ = ε := by linarith
  have heq_t2a : ‖z t₂ - z a‖ = (t₂ - t₁) + ε := by linarith
  have heq_sum : ‖(z t₂ - z t₁) + (z t₁ - z a)‖ = ‖z t₂ - z t₁‖ + ‖z t₁ - z a‖ := by
    rw [sub_add_sub_cancel, heq_t2a, hchord_norm, heq_t1a]
  have hsc := eq_scaled_of_norm_add_eq heq_sum
  rw [hchord_norm, heq_t1a] at hsc
  have hvec : z t₁ - z a = z (t₁ + ε) - z t₁ := by
    have hNh : (N : ℝ) * h = t₂ - t₁ := mul_div_cancel₀ _ hNpos.ne'
    have h_mul : (t₂ - t₁) • (z t₁ - z a) = (t₂ - t₁) • (ε / h) • d := by
      calc
        (t₂ - t₁) • (z t₁ - z a) = ε • (z t₂ - z t₁) := hsc.symm
        _ = ε • ((N : ℝ) • d) := by rw [hchord]
        _ = (ε * N) • d := by rw [smul_smul]
        _ = ((t₂ - t₁) * (ε / h)) • d := by
          congr 1
          rw [← hNh]
          field_simp
        _ = (t₂ - t₁) • (ε / h) • d := by rw [smul_smul]
    have hne : t₂ - t₁ ≠ 0 := (sub_pos.mpr ht₁₂).ne'
    exact ((smul_right_inj hne).mp h_mul).trans hz_t1ε.symm
  have hint1 : z (t₁ + ε) ∈ interior (poly 3) :=
    mem_interior_of_mem_poly_not_bdry (γ (t₁ + ε)).1.2 (hfree (t₁ + ε) ht1ε_mem.1 ht1ε_mem.2)
  exact midpoint_not_bdry hb₁ (γ a).1.2 hint1 hvec
