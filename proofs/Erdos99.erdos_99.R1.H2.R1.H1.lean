import OMAReductions.R_Erdos99_erdos_99_R1_H2_R1
import Mathlib

/-!
# Erdős 99, step R1.H2.R1.H1: a unique diameter pair can be shortened

Let `p q` be the only diameter pair of `A`, `d = q - p`, `P` the projection orthogonal to `d`,
`e ⊥ d` nonzero, and `g` a labelling of `A` that is injective except `g q = g p`. The map
`F t z = (1 - t ^ 5) • (z + t • P z + (t ^ 2 * g z) • e)` shortens `p q` by the factor
`1 - t ^ 5`. A unit pair `w = a - b` grows: at order `t` when `P w ≠ 0`, and at order `t ^ 4`
when `P w = 0` (then `g a ≠ g b`). The remaining pairs have slack and move continuously.
-/

open Filter Metric Topology
open scoped InnerProductSpace

namespace OMA.Erdos99R1H2R1H1

/-- Projection orthogonal to `d`. -/
noncomputable def proj (d z : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  z - (⟪z, d⟫_ℝ / ⟪d, d⟫_ℝ) • d

lemma proj_sub (d a b : EuclideanSpace ℝ (Fin 2)) :
    proj d a - proj d b = proj d (a - b) := by
  simp only [proj, inner_sub_left, sub_div, sub_smul]
  abel

lemma inner_proj (d w : EuclideanSpace ℝ (Fin 2)) : ⟪d, proj d w⟫_ℝ = 0 := by
  by_cases hd : d = 0
  · simp [hd]
  have h : ⟪d, d⟫_ℝ ≠ 0 := by
    rw [real_inner_self_eq_norm_sq]
    exact pow_ne_zero 2 (norm_ne_zero_iff.2 hd)
  simp only [proj, inner_sub_right, real_inner_smul_right]
  rw [div_mul_cancel₀ _ h, real_inner_comm]
  ring

lemma inner_self_proj (d w : EuclideanSpace ℝ (Fin 2)) :
    ⟪w, proj d w⟫_ℝ = ‖proj d w‖ ^ 2 := by
  have h : ⟪w, proj d w⟫_ℝ = ⟪proj d w + (⟪w, d⟫_ℝ / ⟪d, d⟫_ℝ) • d, proj d w⟫_ℝ := by
    congr 1
    simp [proj]
  rw [h, inner_add_left, real_inner_smul_left, real_inner_comm, inner_proj, mul_zero, add_zero,
    real_inner_self_eq_norm_sq]

lemma proj_smul_self (d : EuclideanSpace ℝ (Fin 2)) (hd : d ≠ 0) (c : ℝ) :
    proj d (c • d) = 0 := by
  have h : ⟪d, d⟫_ℝ ≠ 0 := by
    rw [real_inner_self_eq_norm_sq]
    exact pow_ne_zero 2 (norm_ne_zero_iff.2 hd)
  simp only [proj, real_inner_smul_left]
  rw [mul_div_assoc, div_self h, mul_one, sub_self]

lemma inner_proj_left (d w e : EuclideanSpace ℝ (Fin 2)) (he : ⟪d, e⟫_ℝ = 0) :
    ⟪proj d w, e⟫_ℝ = ⟪w, e⟫_ℝ := by
  simp [proj, inner_sub_left, real_inner_smul_left, he]

lemma inner_of_proj_eq_zero (d w e : EuclideanSpace ℝ (Fin 2)) (he : ⟪d, e⟫_ℝ = 0)
    (h : proj d w = 0) : ⟪w, e⟫_ℝ = 0 := by
  rw [← inner_proj_left d w e he, h, inner_zero_left]

lemma norm_sq_expand (w P e : EuclideanSpace ℝ (Fin 2)) (t s : ℝ) :
    ‖w + t • P + s • e‖ ^ 2 = ‖w‖ ^ 2 + 2 * t * ⟪w, P⟫_ℝ + 2 * s * ⟪w, e⟫_ℝ + t ^ 2 * ‖P‖ ^ 2
      + 2 * t * s * ⟪P, e⟫_ℝ + s ^ 2 * ‖e‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
  rw [real_inner_comm w P, real_inner_comm w e, real_inner_comm P e]
  ring

/-- The perturbation. -/
noncomputable def F (d e : EuclideanSpace ℝ (Fin 2)) (g : EuclideanSpace ℝ (Fin 2) → ℝ) (t : ℝ)
    (z : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  (1 - t ^ 5) • (z + t • proj d z + (t ^ 2 * g z) • e)

lemma F_sub (d e : EuclideanSpace ℝ (Fin 2)) (g : EuclideanSpace ℝ (Fin 2) → ℝ) (t : ℝ)
    (a b : EuclideanSpace ℝ (Fin 2)) :
    F d e g t a - F d e g t b =
      (1 - t ^ 5) • ((a - b) + t • proj d (a - b) + (t ^ 2 * (g a - g b)) • e) := by
  rw [← proj_sub]
  simp only [F]
  module

lemma dist_F_sq (d e : EuclideanSpace ℝ (Fin 2)) (g : EuclideanSpace ℝ (Fin 2) → ℝ) (t : ℝ)
    (a b : EuclideanSpace ℝ (Fin 2)) (he : ⟪d, e⟫_ℝ = 0) :
    dist (F d e g t a) (F d e g t b) ^ 2 = (1 - t ^ 5) ^ 2 * (‖a - b‖ ^ 2
      + (2 * t + t ^ 2) * ‖proj d (a - b)‖ ^ 2
      + (2 * t ^ 2 * (g a - g b) + 2 * t ^ 3 * (g a - g b)) * ⟪a - b, e⟫_ℝ
      + t ^ 4 * (g a - g b) ^ 2 * ‖e‖ ^ 2) := by
  rw [dist_eq_norm, F_sub, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, norm_sq_expand,
    inner_self_proj, inner_proj_left d _ e he]
  ring

lemma continuous_F (d e : EuclideanSpace ℝ (Fin 2)) (g : EuclideanSpace ℝ (Fin 2) → ℝ)
    (z : EuclideanSpace ℝ (Fin 2)) : Continuous (fun t : ℝ => F d e g t z) := by
  unfold F
  fun_prop

lemma F_zero (d e : EuclideanSpace ℝ (Fin 2)) (g : EuclideanSpace ℝ (Fin 2) → ℝ)
    (z : EuclideanSpace ℝ (Fin 2)) : F d e g 0 z = z := by
  simp [F]

lemma tendsto_dist_F (d e : EuclideanSpace ℝ (Fin 2)) (g : EuclideanSpace ℝ (Fin 2) → ℝ)
    (a b : EuclideanSpace ℝ (Fin 2)) :
    Tendsto (fun t : ℝ => dist (F d e g t a) (F d e g t b)) (𝓝[>] 0) (𝓝 (dist a b)) := by
  have h : Continuous (fun t : ℝ => dist (F d e g t a) (F d e g t b)) :=
    (continuous_F d e g a).dist (continuous_F d e g b)
  have h0 := h.tendsto 0
  simp only [F_zero] at h0
  exact h0.mono_left nhdsWithin_le_nhds

/-- A unit pair is not shortened, for small positive `t`. -/
lemma unit_pair (d e : EuclideanSpace ℝ (Fin 2)) (g : EuclideanSpace ℝ (Fin 2) → ℝ)
    (a b : EuclideanSpace ℝ (Fin 2)) (he : ⟪d, e⟫_ℝ = 0) (he0 : e ≠ 0)
    (hab : dist a b = 1) (hg : proj d (a - b) = 0 → g a ≠ g b) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), 1 ≤ dist (F d e g t a) (F d e g t b) := by
  have hw : ‖a - b‖ = 1 := by rw [← dist_eq_norm]; exact hab
  set G := g a - g b with hG
  set k := ⟪a - b, e⟫_ℝ with hk
  set c := ‖proj d (a - b)‖ ^ 2 with hc
  set E2 := ‖e‖ ^ 2 with hE2
  have hE2pos : 0 < E2 := by
    rw [hE2]; exact pow_pos (norm_pos_iff.2 he0) 2
  have hpos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  have key : ∀ t : ℝ, dist (F d e g t a) (F d e g t b) ^ 2 = (1 - t ^ 5) ^ 2 * (1
      + (2 * t + t ^ 2) * c + (2 * t ^ 2 * G + 2 * t ^ 3 * G) * k + t ^ 4 * G ^ 2 * E2) := by
    intro t
    rw [dist_F_sq d e g t a b he, hw]
    ring
  suffices h : ∀ᶠ t in 𝓝[>] (0 : ℝ), 1 ≤ dist (F d e g t a) (F d e g t b) ^ 2 by
    filter_upwards [h] with t ht
    have h0 := dist_nonneg (x := F d e g t a) (y := F d e g t b)
    nlinarith
  by_cases hP : proj d (a - b) = 0
  · -- parallel unit pair: growth of order `t ^ 4`
    have hk0 : k = 0 := inner_of_proj_eq_zero d (a - b) e he hP
    have hc0 : c = 0 := by rw [hc, hP, norm_zero]; ring
    have hG0 : G ≠ 0 := sub_ne_zero.2 (hg hP)
    have hψ : Tendsto (fun t : ℝ => (1 - t ^ 5) ^ 2 * G ^ 2 * E2 - 2 * t + t ^ 6) (𝓝[>] 0)
        (𝓝 (G ^ 2 * E2)) := by
      have : Continuous (fun t : ℝ => (1 - t ^ 5) ^ 2 * G ^ 2 * E2 - 2 * t + t ^ 6) := by
        fun_prop
      have h0 := this.tendsto 0
      convert h0.mono_left nhdsWithin_le_nhds using 2
      ring
    have hlim := hψ.eventually (lt_mem_nhds (by positivity : (0 : ℝ) < G ^ 2 * E2))
    filter_upwards [hlim, hpos] with t ht htp
    rw [key t, hk0, hc0]
    have : (1 - t ^ 5) ^ 2 * (1 + (2 * t + t ^ 2) * 0 + (2 * t ^ 2 * G + 2 * t ^ 3 * G) * 0
        + t ^ 4 * G ^ 2 * E2) - 1 = t ^ 4 * ((1 - t ^ 5) ^ 2 * G ^ 2 * E2 - 2 * t + t ^ 6) := by
      ring
    have h4 : 0 < t ^ 4 := by positivity
    nlinarith [mul_pos h4 ht]
  · -- transversal unit pair: growth of order `t`
    have hcpos : 0 < c := by
      rw [hc]; exact pow_pos (norm_pos_iff.2 hP) 2
    have hφ : Tendsto (fun t : ℝ => (1 - t ^ 5) ^ 2 * ((2 + t) * c + (2 * t * G + 2 * t ^ 2 * G) * k
        + t ^ 3 * G ^ 2 * E2) - 2 * t ^ 4 + t ^ 9) (𝓝[>] 0) (𝓝 (2 * c)) := by
      have : Continuous (fun t : ℝ => (1 - t ^ 5) ^ 2 * ((2 + t) * c
          + (2 * t * G + 2 * t ^ 2 * G) * k + t ^ 3 * G ^ 2 * E2) - 2 * t ^ 4 + t ^ 9) := by
        fun_prop
      have h0 := this.tendsto 0
      convert h0.mono_left nhdsWithin_le_nhds using 2
      ring
    have hlim := hφ.eventually (lt_mem_nhds (by positivity : (0 : ℝ) < 2 * c))
    filter_upwards [hlim, hpos] with t ht htp
    rw [key t]
    have : (1 - t ^ 5) ^ 2 * (1 + (2 * t + t ^ 2) * c + (2 * t ^ 2 * G + 2 * t ^ 3 * G) * k
        + t ^ 4 * G ^ 2 * E2) - 1 = t * ((1 - t ^ 5) ^ 2 * ((2 + t) * c
          + (2 * t * G + 2 * t ^ 2 * G) * k + t ^ 3 * G ^ 2 * E2) - 2 * t ^ 4 + t ^ 9) := by
      ring
    nlinarith [mul_pos htp ht]

end OMA.Erdos99R1H2R1H1

open OMA.Erdos99R1H2R1H1 in
theorem OMA.solution : OMA.R_Erdos99_erdos_99_R1_H2_R1.H1 := by
  classical
  intro A p q h3 hp hq hsep hd huniq
  set D := diam (A : Set (EuclideanSpace ℝ (Fin 2))) with hD
  have hbdd : Bornology.IsBounded (A : Set (EuclideanSpace ℝ (Fin 2))) :=
    A.finite_toSet.isBounded
  have hle : ∀ a ∈ A, ∀ b ∈ A, dist a b ≤ D := fun a ha b hb =>
    dist_le_diam_of_mem hbdd (Finset.mem_coe.2 ha) (Finset.mem_coe.2 hb)
  -- the diameter exceeds one
  have hD1 : 1 < D := by
    by_contra hcon
    have hcon' : D ≤ 1 := not_lt.1 hcon
    have h1 := Finset.pred_card_le_card_erase (s := A) (a := p)
    have h2 := Finset.pred_card_le_card_erase (s := A.erase p) (a := q)
    obtain ⟨r, hr⟩ := Finset.card_pos.1 (show 0 < ((A.erase p).erase q).card by omega)
    simp only [Finset.mem_erase] at hr
    obtain ⟨hrq, hrp, hrA⟩ := hr
    have h4 := hsep p hp r hrA (Ne.symm hrp)
    have h5 := hle p hp r hrA
    rcases huniq p hp r hrA (by linarith) with h | h
    · exact hrq h.2
    · exact hrp h.2
  have hpq : p ≠ q := by
    intro h
    rw [h, dist_self] at hd
    linarith
  -- the direction of the diameter and a normal vector
  set d : EuclideanSpace ℝ (Fin 2) := q - p with hdd
  set e : EuclideanSpace ℝ (Fin 2) := !₂[-(d 1), d 0] with hee
  have he : ⟪d, e⟫_ℝ = 0 := by
    simp [hee, PiLp.inner_apply, Fin.sum_univ_two]
    ring
  have hd0 : d ≠ 0 := sub_ne_zero.2 (Ne.symm hpq)
  have he0 : e ≠ 0 := by
    intro h
    apply hd0
    have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 0) h
    have h1 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 1) h
    simp [hee] at h0 h1
    ext i
    fin_cases i
    · simpa using h1
    · simpa using h0
  -- a labelling, injective on `A` except that `q` gets the label of `p`
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun z =>
    if h : z ∈ A then ((A.equivFin ⟨z, h⟩ : ℕ) : ℝ) else 0
  have hf : ∀ a ∈ A, ∀ b ∈ A, f a = f b → a = b := by
    intro a ha b hb h
    simp only [f, dif_pos ha, dif_pos hb, Nat.cast_inj, Fin.val_inj] at h
    exact congrArg Subtype.val (A.equivFin.injective h)
  let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun z => if z = q then f p else f z
  have hgpq : g p = g q := by simp [g]
  have hg : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → ¬ ((a = p ∧ b = q) ∨ (a = q ∧ b = p)) → g a ≠ g b := by
    intro a ha b hb hab hnot h
    by_cases haq : a = q
    · by_cases hbq : b = q
      · exact hab (haq.trans hbq.symm)
      · simp only [g, haq, hbq, if_true, if_false] at h
        have := hf p hp b hb h
        exact hnot (Or.inr ⟨haq, this.symm⟩)
    · by_cases hbq : b = q
      · simp only [g, haq, hbq, if_true, if_false] at h
        have := hf a ha p hp h
        exact hnot (Or.inl ⟨this, hbq⟩)
      · simp only [g, haq, hbq, if_false] at h
        exact hab (hf a ha b hb h)
  -- every pair behaves well for small positive `t`
  have hpair : ∀ x ∈ A ×ˢ A, ∀ᶠ t in 𝓝[>] (0 : ℝ), x.1 ≠ x.2 →
      1 ≤ dist (F d e g t x.1) (F d e g t x.2) ∧ dist (F d e g t x.1) (F d e g t x.2) < D := by
    rintro ⟨a, b⟩ hx
    obtain ⟨ha, hb⟩ := Finset.mem_product.1 hx
    simp only at ha hb ⊢
    by_cases hab : a = b
    · exact Eventually.of_forall fun t h => absurd hab h
    have h1 := hsep a ha b hb hab
    have hlow : ∀ᶠ t in 𝓝[>] (0 : ℝ), 1 ≤ dist (F d e g t a) (F d e g t b) := by
      rcases h1.lt_or_eq with hlt | heq
      · exact ((tendsto_dist_F d e g a b).eventually (lt_mem_nhds hlt)).mono fun t ht => ht.le
      · refine unit_pair d e g a b he he0 heq.symm ?_
        intro _
        refine hg a ha b hb hab ?_
        rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · linarith
        · rw [dist_comm] at hd; linarith
    have hhigh : ∀ᶠ t in 𝓝[>] (0 : ℝ), dist (F d e g t a) (F d e g t b) < D := by
      by_cases hdiam : (a = p ∧ b = q) ∨ (a = q ∧ b = p)
      · have hw : proj d (a - b) = 0 ∧ g a - g b = 0 ∧ ‖a - b‖ = D := by
          rcases hdiam with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · refine ⟨?_, by rw [hgpq]; ring, by rw [← dist_eq_norm]; exact hd⟩
            rw [show a - b = (-1 : ℝ) • d by rw [hdd]; module]
            exact proj_smul_self d hd0 _
          · refine ⟨?_, by rw [hgpq]; ring, by rw [← dist_eq_norm, dist_comm]; exact hd⟩
            rw [show a - b = (1 : ℝ) • d by rw [hdd]; module]
            exact proj_smul_self d hd0 _
        obtain ⟨hP, hG, hn⟩ := hw
        have hI : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Set.Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT (by norm_num)
        filter_upwards [hI] with t ht
        obtain ⟨ht0, ht1⟩ := ht
        have hsq : dist (F d e g t a) (F d e g t b) ^ 2 = (1 - t ^ 5) ^ 2 * D ^ 2 := by
          rw [dist_F_sq d e g t a b he, hP, hG, hn]
          simp
        have ht5 : 0 < t ^ 5 := by positivity
        have ht5' : t ^ 5 < 1 := pow_lt_one₀ ht0.le ht1 (by norm_num)
        have hD2 : 0 < D ^ 2 := pow_pos (by linarith) 2
        have hlt : (1 - t ^ 5) ^ 2 * D ^ 2 < D ^ 2 := by
          have : (1 - t ^ 5) ^ 2 < 1 := by nlinarith
          nlinarith
        by_contra hge
        have hge' := not_lt.1 hge
        have : D ^ 2 ≤ dist (F d e g t a) (F d e g t b) ^ 2 :=
          pow_le_pow_left₀ (by linarith) hge' 2
        linarith
      · have hlt : dist a b < D := lt_of_le_of_ne (hle a ha b hb) fun h => hdiam (huniq a ha b hb h)
        exact (tendsto_dist_F d e g a b).eventually (gt_mem_nhds hlt)
    filter_upwards [hlow, hhigh] with t h1 h2 _
    exact ⟨h1, h2⟩
  -- fix a small positive `t` that works for all pairs at once
  have hall := (Filter.eventually_all_finset (A ×ˢ A)).2 hpair
  obtain ⟨t, ht⟩ := hall.exists
  refine ⟨A.image (F d e g t), ?_, ?_, ?_⟩
  · apply Finset.card_image_of_injOn
    intro a ha b hb hab
    by_contra hne
    have := (ht (a, b) (Finset.mem_product.2 ⟨ha, hb⟩) hne).1
    simp only at this
    rw [hab, dist_self] at this
    linarith
  · intro x hx y hy hxy
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hy
    have hab : a ≠ b := fun h => hxy (by rw [h])
    exact (ht (a, b) (Finset.mem_product.2 ⟨ha, hb⟩) hab).1
  · obtain ⟨x0, hx0, hmax⟩ := Finset.exists_max_image (A ×ˢ A)
      (fun x => dist (F d e g t x.1) (F d e g t x.2)) ⟨(p, p), Finset.mem_product.2 ⟨hp, hp⟩⟩
    have hx0D : dist (F d e g t x0.1) (F d e g t x0.2) < D := by
      by_cases h : x0.1 = x0.2
      · rw [h, dist_self]; linarith
      · exact (ht x0 hx0 h).2
    refine lt_of_le_of_lt ?_ hx0D
    apply Metric.diam_le_of_forall_dist_le dist_nonneg
    intro x hx y hy
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hy)
    exact hmax (a, b) (Finset.mem_product.2 ⟨ha, hb⟩)
