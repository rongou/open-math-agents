import OMAStatements.S_mo_123025

open Set Complex Filter
open scoped Topology

noncomputable section

namespace Task

def A : Set ℂ := {s | 1/4 < ‖s‖ ∧ ‖s‖ < 1/2}
def J : ℂ → ℂ := fun s => s + s⁻¹
def G : ℂ → ℂ := fun s => s^3/3 - s
def U : Set ℂ := G '' A
def f : ℂ → ℂ := fun z => J (Function.invFunOn G A z)

lemma A_open : IsOpen A := by
  exact (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

lemma A_nonempty : A.Nonempty := by
  refine ⟨(3/8 : ℂ), ?_⟩
  norm_num [A]

lemma s_ne_zero_of_mem_A {s : ℂ} (hs : s ∈ A) : s ≠ 0 := by
  intro h
  subst h
  simp [A] at hs
  linarith

lemma G_deriv (s : ℂ) : HasDerivAt G (s^2 - 1) s := by
  have h1 : HasDerivAt (fun s : ℂ => s^3/3) (s^2) s :=
    ((hasDerivAt_pow 3 s).div_const (3:ℂ)).congr_deriv (by ring)
  have h2 : HasDerivAt (fun s : ℂ => s) (1:ℂ) s := hasDerivAt_id s
  unfold G
  exact h1.sub h2

lemma J_deriv (s : ℂ) (hs : s ≠ 0) : HasDerivAt J (1 - s⁻¹^2) s := by
  have h1 : HasDerivAt (fun s : ℂ => s) (1:ℂ) s := hasDerivAt_id s
  have h2 : HasDerivAt (fun s : ℂ => s⁻¹) (-(s^2)⁻¹) s := hasDerivAt_inv hs
  unfold J
  exact (h1.add h2).congr_deriv (by rw [inv_pow]; ring)

lemma G_inj : Set.InjOn G A := by
  intro s hs t ht h
  have hfac : G s - G t = (s - t) * ((s^2 + s*t + t^2)/3 - 1) := by
    unfold G
    ring
  have hsub : G s - G t = 0 := sub_eq_zero.mpr h
  rw [hfac] at hsub
  rcases mul_eq_zero.mp hsub with h1 | h2
  · exact sub_eq_zero.mp h1
  · exfalso
    have h3 : s^2 + s*t + t^2 = 3 := by
      linear_combination 3 * h2
    have hnorm : ‖s^2 + s*t + t^2‖ = 3 := by
      rw [h3]
      norm_num
    have hbound : ‖s^2 + s*t + t^2‖ ≤ ‖s‖^2 + ‖s‖*‖t‖ + ‖t‖^2 := by
      calc ‖s^2 + s*t + t^2‖ ≤ ‖s^2 + s*t‖ + ‖t^2‖ := norm_add_le (s^2 + s*t) (t^2)
        _ ≤ (‖s^2‖ + ‖s*t‖) + ‖t^2‖ := by
            have h := norm_add_le (s^2) (s*t)
            linarith
        _ = ‖s‖^2 + ‖s‖*‖t‖ + ‖t‖^2 := by
            simp [norm_pow]
    have hlt : ‖s‖^2 + ‖s‖*‖t‖ + ‖t‖^2 < 3/4 := by
      have hnn1 := norm_nonneg s
      have hnn2 := norm_nonneg t
      have hs2 := hs.2
      have ht2 := ht.2
      nlinarith [mul_nonneg hnn1 hnn2]
    linarith

lemma J_inj : Set.InjOn J A := by
  intro s hs t ht h
  have hs0 := s_ne_zero_of_mem_A hs
  have ht0 := s_ne_zero_of_mem_A ht
  have hfac : J s - J t = (s - t) * (1 - (s*t)⁻¹) := by
    unfold J
    field_simp [hs0, ht0]
    ring
  have hsub : J s - J t = 0 := sub_eq_zero.mpr h
  rw [hfac] at hsub
  rcases mul_eq_zero.mp hsub with h1 | h2
  · exact sub_eq_zero.mp h1
  · exfalso
    have h3 : s*t = 1 := by
      have := sub_eq_zero.mp h2
      exact inv_eq_one.mp this.symm
    have hnorm : ‖s*t‖ = 1 := by
      rw [h3]
      norm_num
    rw [norm_mul] at hnorm
    have hs2 := hs.2
    have ht2 := ht.2
    have hnn1 := norm_nonneg s
    have hnn2 := norm_nonneg t
    nlinarith [mul_nonneg hnn1 hnn2]

lemma G_deriv_ne {s : ℂ} (hs : s ∈ A) : s^2 - 1 ≠ 0 := by
  intro h
  have h2 : s^2 = 1 := sub_eq_zero.mp h
  have hnorm : ‖s‖^2 = 1 := by
    rw [← norm_pow, h2]
    norm_num
  have hs2 := hs.2
  nlinarith [norm_nonneg s]

lemma G_strict (s : ℂ) : HasStrictDerivAt G (s^2 - 1) s := by
  have h1 : HasStrictDerivAt (fun s : ℂ => s^3/3) (s^2) s :=
    ((hasStrictDerivAt_pow 3 s).div_const (3:ℂ)).congr_deriv (by ring)
  have h2 : HasStrictDerivAt (fun s : ℂ => s) (1:ℂ) s := hasStrictDerivAt_id s
  unfold G
  exact h1.sub h2

lemma U_open : IsOpen U := by
  apply isOpen_iff_mem_nhds.2
  rintro y ⟨s, hs, rfl⟩
  have hmap := (G_strict s).map_nhds_eq (G_deriv_ne hs)
  have hA : A ∈ 𝓝 s := A_open.mem_nhds hs
  have him : G '' A ∈ map G (𝓝 s) := image_mem_map hA
  rw [hmap] at him
  exact him

lemma U_nonempty : U.Nonempty := by
  obtain ⟨s, hs⟩ := A_nonempty
  exact ⟨G s, ⟨s, hs, rfl⟩⟩

lemma inv_mem {z : ℂ} (hz : z ∈ U) : Function.invFunOn G A z ∈ A := by
  obtain ⟨s, hs, rfl⟩ := hz
  exact Function.invFunOn_mem ⟨s, hs, rfl⟩

lemma inv_eq {z : ℂ} (hz : z ∈ U) : G (Function.invFunOn G A z) = z := by
  obtain ⟨s, hs, rfl⟩ := hz
  exact Function.invFunOn_eq ⟨s, hs, rfl⟩

lemma f_deriv {z : ℂ} (hz : z ∈ U) :
    HasDerivAt f ((Function.invFunOn G A z)⁻¹^2) z := by
  set s := Function.invFunOn G A z with hsdef
  have hs := inv_mem hz
  have hzs : G s = z := inv_eq hz
  have hs0 : s ≠ 0 := s_ne_zero_of_mem_A hs
  have hne : s^2 - 1 ≠ 0 := G_deriv_ne hs
  have hg : ∀ᶠ x in 𝓝 s, Function.invFunOn G A (G x) = x :=
    Filter.eventually_of_mem (A_open.mem_nhds hs) (fun x hx => G_inj.leftInvOn_invFunOn hx)
  have hinv : HasDerivAt (Function.invFunOn G A) (s^2 - 1)⁻¹ z := by
    have h := ((G_strict s).to_local_left_inverse hne hg).hasDerivAt
    rwa [hzs] at h
  have hJ := J_deriv s hs0
  have hcomp := hJ.comp z hinv
  unfold f
  apply hcomp.congr_deriv
  have h2 : (1:ℂ) - s⁻¹^2 = (s^2 - 1)/s^2 := by
    rw [inv_pow]
    field_simp [hs0]
  rw [h2]
  rw [div_mul_eq_mul_div, mul_inv_cancel₀ hne, one_div, inv_pow]

lemma deriv_f {z : ℂ} (hz : z ∈ U) : deriv f z = (Function.invFunOn G A z)⁻¹^2 := by
  exact (f_deriv hz).deriv

lemma deriv_f_ne {z : ℂ} (hz : z ∈ U) : deriv f z ≠ 0 := by
  rw [deriv_f hz]
  exact pow_ne_zero 2 (inv_ne_zero (s_ne_zero_of_mem_A (inv_mem hz)))

lemma f_inj : Set.InjOn f U := by
  intro z hz w hw h
  have hs := inv_mem hz
  have ht := inv_mem hw
  have hJ : J (Function.invFunOn G A z) = J (Function.invFunOn G A w) := h
  have hst : Function.invFunOn G A z = Function.invFunOn G A w := J_inj hs ht hJ
  have hzs := inv_eq hz
  have hws := inv_eq hw
  rw [← hzs, ← hws, hst]

lemma density_eq {z : ℂ} (hz : z ∈ U) : (‖deriv f z‖ ^ 2)⁻¹ = ‖Function.invFunOn G A z‖^4 := by
  rw [deriv_f hz]
  simp [norm_pow, norm_inv, ← pow_mul]

lemma dist_sum (s : ℂ) (hs : s ≠ 0) :
    dist (J s) 2 + dist (J s) (-2) = 2 * (‖s‖ + ‖s‖⁻¹) := by
  have h1 : s + s⁻¹ - 2 = (s - 1)^2/s := by
    field_simp [hs]
    ring
  have h2 : s + s⁻¹ - (-2) = (s + 1)^2/s := by
    field_simp [hs]
    ring
  have hd1 : dist (J s) 2 = ‖s - 1‖^2/‖s‖ := by
    unfold J
    rw [dist_eq_norm, h1, norm_div, norm_pow]
  have hd2 : dist (J s) (-2) = ‖s + 1‖^2/‖s‖ := by
    unfold J
    rw [dist_eq_norm, h2, norm_div, norm_pow]
  have hpar : ‖s - 1‖^2 + ‖s + 1‖^2 = 2 * ‖s‖^2 + 2 := by
    simp only [Complex.sq_norm]
    rw [Complex.normSq_sub, Complex.normSq_add]
    simp [Complex.normSq_one]
    ring
  rw [hd1, hd2, ← add_div, hpar]
  have hsn : ‖s‖ ≠ 0 := norm_ne_zero_iff.mpr hs
  field_simp [hsn]

lemma ellipse_iff (ρ : ℝ) (hρ : 1/4 < ρ ∧ ρ < 1/2) (w : ℂ) :
    w ∈ {w : ℂ | dist w 2 + dist w (-2) = 2 * (ρ + ρ⁻¹)} ↔
      ∃ s ∈ A, ‖s‖ = ρ ∧ J s = w := by
  constructor
  · intro hw
    obtain ⟨δ, hδ⟩ := Complex.isSquare (w^2 - 4)
    set s := (w + δ)/2 with hsdef
    have hs_quad : s^2 - w*s + 1 = 0 := by
      change ((w + δ)/2)^2 - w*((w + δ)/2) + 1 = 0
      linear_combination (-1/4 : ℂ) * hδ
    have hs0 : s ≠ 0 := by
      intro h
      rw [h] at hs_quad
      simp at hs_quad
    have hJs : J s = w := by
      unfold J
      field_simp [hs0]
      linear_combination hs_quad
    have hd := dist_sum s hs0
    rw [hJs] at hd
    have hw' : dist w 2 + dist w (-2) = 2 * (ρ + ρ⁻¹) := hw
    have hr : ‖s‖ + ‖s‖⁻¹ = ρ + ρ⁻¹ := by
      have h2 : 2 * (‖s‖ + ‖s‖⁻¹) = 2 * (ρ + ρ⁻¹) := hd.symm.trans hw'
      linarith
    have hρ0 : 0 < ρ := by linarith [hρ.1]
    have hr0 : 0 < ‖s‖ := norm_pos_iff.mpr hs0
    have hfactor : (‖s‖ - ρ) * (1 - (‖s‖*ρ)⁻¹) = 0 := by
      calc (‖s‖ - ρ) * (1 - (‖s‖*ρ)⁻¹)
          = (‖s‖ - ρ) - (‖s‖ - ρ)*(‖s‖*ρ)⁻¹ := by ring
        _ = (‖s‖ - ρ) - (ρ⁻¹ - ‖s‖⁻¹) := by
            congr 1
            field_simp [hr0.ne', hρ0.ne']
        _ = (‖s‖ + ‖s‖⁻¹) - (ρ + ρ⁻¹) := by ring
        _ = 0 := by rw [hr]; ring
    rcases mul_eq_zero.mp hfactor with h | h
    · have hnorm : ‖s‖ = ρ := sub_eq_zero.mp h
      exact ⟨s, ⟨by rw [hnorm]; exact hρ.1, by rw [hnorm]; exact hρ.2⟩, hnorm, hJs⟩
    · have hprod : ‖s‖*ρ = 1 := by
        have := sub_eq_zero.mp h
        exact inv_eq_one.mp this.symm
      have hnorm : ‖s‖ = ρ⁻¹ := eq_inv_of_mul_eq_one_left hprod
      refine ⟨s⁻¹, ?_, ?_, ?_⟩
      · constructor
        · rw [norm_inv, hnorm, inv_inv]
          exact hρ.1
        · rw [norm_inv, hnorm, inv_inv]
          exact hρ.2
      · rw [norm_inv, hnorm, inv_inv]
      · unfold J
        rw [inv_inv]
        rw [add_comm]
        exact hJs
  · rintro ⟨s, hs, hnorm, rfl⟩
    have hd := dist_sum s (s_ne_zero_of_mem_A hs)
    rw [hnorm] at hd
    exact hd

theorem claim_holds : OMA.S_mo_123025.Claim := by
  refine ⟨U, f, U_nonempty, U_open, f_inj, ?_, ?_⟩
  · intro z hz
    exact ⟨by rw [deriv_f hz]; exact f_deriv hz, deriv_f_ne hz⟩
  · intro c
    dsimp
    intro hL
    obtain ⟨w0, hw0⟩ := hL
    obtain ⟨z0, hz0, rfl⟩ := hw0
    obtain ⟨hz0U, hz0c⟩ := hz0
    rw [density_eq hz0U] at hz0c
    set ρ := ‖Function.invFunOn G A z0‖ with hρdef
    have hρA : Function.invFunOn G A z0 ∈ A := inv_mem hz0U
    have hρ : 1/4 < ρ ∧ ρ < 1/2 := ⟨hρA.1, hρA.2⟩
    have hρ0 : 0 < ρ := by linarith [hρ.1]
    have hLeq : Set.image f {z : ℂ | z ∈ U ∧ (‖deriv f z‖ ^ 2)⁻¹ = c} =
        {w : ℂ | dist w 2 + dist w (-2) = 2 * (ρ + ρ⁻¹)} := by
      ext w
      constructor
      · intro hw
        obtain ⟨z, hz, rfl⟩ := hw
        obtain ⟨hzU, hzc⟩ := hz
        rw [density_eq hzU] at hzc
        have hnorm : ‖Function.invFunOn G A z‖ = ρ := by
          have h4 : ‖Function.invFunOn G A z‖^4 = ρ^4 := hzc.trans hz0c.symm
          exact pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) (by norm_num) |>.mp h4
        exact (ellipse_iff ρ hρ (f z)).mpr ⟨Function.invFunOn G A z, inv_mem hzU, hnorm, rfl⟩
      · intro hw
        obtain ⟨s, hs, hnorm, rfl⟩ := (ellipse_iff ρ hρ w).mp hw
        refine ⟨G s, ⟨⟨s, hs, rfl⟩, ?_⟩, ?_⟩
        · rw [density_eq ⟨s, hs, rfl⟩, G_inj.leftInvOn_invFunOn hs, hnorm]
          exact hz0c
        · unfold f
          rw [G_inj.leftInvOn_invFunOn hs]
    refine ⟨(2:ℂ), (-2:ℂ), 2 * (ρ + ρ⁻¹), ?_, ?_, hLeq⟩
    · norm_num
    · rw [dist_eq_norm]
      have hinv : (2:ℝ) < ρ⁻¹ := by
        have := (inv_lt_inv₀ (by norm_num : (0:ℝ)<1/2) hρ0).2 hρ.2
        norm_num at this
        exact this
      norm_num
      linarith
end Task

theorem OMA.solution : type_of% @OMA.S_mo_123025.main := Task.claim_holds
