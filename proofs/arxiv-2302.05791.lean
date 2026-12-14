import OMAStatements.S_arxiv_2302_05791
import Mathlib

open OMA.S_arxiv_2302_05791

theorem OMA.clean (m1 m2 m3 m4 m5 θ1 θ2 θ3 θ4 θ5 : ℝ) (h1 : 0 < m1) (h2 : 0 < m2) (h3 : 0 < m3)
    (h4 : 0 < m4) (h5 : 0 < m5) (h : LinSys m1 m2 m3 m4 m5 θ1 θ2 θ3 θ4 θ5) :
    m1*(θ4-θ3) = m3*(θ2-θ1) ∧ -m3*θ5 = m5*(θ4-θ3) ∧ m4*(θ3-θ2) = m2*(θ5-θ4) := by
  obtain ⟨e1, e2, e3⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · field_simp at e1; linarith
  · field_simp at e2; linarith
  · field_simp at e3; linarith

theorem OMA.solve (m1 m2 m3 m4 m5 θ1 θ2 θ3 θ4 θ5 : ℝ) (h1 : 0 < m1) (h2 : 0 < m2) (h3 : 0 < m3)
    (h4 : 0 < m4) (h5 : 0 < m5) (hs : m1 + m3 + m5 = 1) (hs2 : m2 + m4 = 1) (hD : m4 - m5 ≠ 0)
    (h : LinSys m1 m2 m3 m4 m5 θ1 θ2 θ3 θ4 θ5) :
    θ2 = θ1 + m1*(θ4-m4*θ1)/(m4-m5) ∧ θ3 = θ4 - m3*(θ4-m4*θ1)/(m4-m5) ∧
      θ5 = -m5*(θ4-m4*θ1)/(m4-m5) := by
  obtain ⟨e1, e2, e3⟩ := OMA.clean m1 m2 m3 m4 m5 θ1 θ2 θ3 θ4 θ5 h1 h2 h3 h4 h5 h
  have hm1 : m1 = 1 - m3 - m5 := by linarith
  have hm2 : m2 = 1 - m4 := by linarith
  subst hm1 hm2
  have key : (m4 - m5) * (θ4 - θ3) = m3 * (θ4 - m4*θ1) := by
    linear_combination m4*e1 + (1-m4)*e2 - m3*e3
  have k2 : (θ2 - θ1) * (m4 - m5) = (1-m3-m5) * (θ4 - m4*θ1) := by
    apply mul_left_cancel₀ h3.ne'
    linear_combination -(m4-m5)*e1 + (1-m3-m5)*key
  have k5 : θ5 * (m4 - m5) = -m5 * (θ4 - m4*θ1) := by
    apply mul_left_cancel₀ h3.ne'
    linear_combination -(m4-m5)*e2 - m5*key
  have k3 : (θ4 - θ3) * (m4 - m5) = m3 * (θ4 - m4*θ1) := by linear_combination key
  refine ⟨?_, ?_, ?_⟩
  · have : θ2 - θ1 = (1-m3-m5)*(θ4-m4*θ1)/(m4-m5) := by rw [eq_div_iff hD]; exact k2
    linarith
  · have : θ4 - θ3 = m3*(θ4-m4*θ1)/(m4-m5) := by rw [eq_div_iff hD]; exact k3
    linarith
  · rw [eq_div_iff hD]; exact k5

theorem OMA.lo_eq (m1 m4 m5 : ℝ) (h1 : 0 < m1) (h5 : 0 < m5) :
    m4 - ((1 / m5) * m4 - 1) / (m1 * (1 / m5)) = m4 - (m4 - m5) / m1 := by
  field_simp

theorem OMA.unclean (m1 m2 m3 m4 m5 θ1 θ2 θ3 θ4 θ5 : ℝ) (h1 : 0 < m1) (h2 : 0 < m2) (h3 : 0 < m3)
    (h4 : 0 < m4) (h5 : 0 < m5)
    (e1 : m1*(θ4-θ3) = m3*(θ2-θ1)) (e2 : -m3*θ5 = m5*(θ4-θ3)) (e3 : m4*(θ3-θ2) = m2*(θ5-θ4)) :
    LinSys m1 m2 m3 m4 m5 θ1 θ2 θ3 θ4 θ5 := by
  refine ⟨?_, ?_, ?_⟩
  · field_simp; linarith
  · field_simp; linarith
  · field_simp; linarith

theorem OMA.solution : type_of% @OMA.S_arxiv_2302_05791.main := by
  intro m1 m2 m3 m4 m5 h1 h2 h3 h4 h5 hs hs2 hv
  have hDp : 0 < m4 - m5 := by linarith
  have hD : m4 - m5 ≠ 0 := hDp.ne'
  have hlo := OMA.lo_eq m1 m4 m5 h1 h5
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro θ1 θ4
    refine ⟨(θ1 + m1*(θ4-m4*θ1)/(m4-m5), θ4 - m3*(θ4-m4*θ1)/(m4-m5), -m5*(θ4-m4*θ1)/(m4-m5)), ?_, ?_⟩
    · have hm1 : m1 = 1 - m3 - m5 := by linarith
      have hm2 : m2 = 1 - m4 := by linarith
      apply OMA.unclean m1 m2 m3 m4 m5 _ _ _ _ _ h1 h2 h3 h4 h5
      · field_simp; ring
      · field_simp; ring
      · subst hm1 hm2; field_simp; ring
    · rintro ⟨a, b, c⟩ hh
      obtain ⟨ha, hb, hc⟩ := OMA.solve m1 m2 m3 m4 m5 θ1 a b θ4 c h1 h2 h3 h4 h5 hs hs2 hD hh
      simp only [ha, hb, hc]
  · have hq : 0 < (m4 - m5) / m1 := div_pos hDp h1
    set r := (m4 + max (m4 - (m4 - m5) / m1) (m4/2)) / 2 with hr
    have hmx1 : m4 - (m4 - m5) / m1 ≤ max (m4 - (m4 - m5) / m1) (m4/2) := le_max_left _ _
    have hmx2 : m4/2 ≤ max (m4 - (m4 - m5) / m1) (m4/2) := le_max_right _ _
    have hmx3 : max (m4 - (m4 - m5) / m1) (m4/2) < m4 := max_lt (by linarith) (by linarith)
    refine ⟨(-1, -r), ?_⟩
    refine ⟨by norm_num, by linarith, ?_, ?_⟩
    · show _ < (-r) / (-1)
      rw [hlo, neg_div_neg_eq, div_one]; linarith
    · show (-r) / (-1) < m4
      rw [neg_div_neg_eq, div_one]; linarith
  · have : ThetaL m1 m4 m5 = {p : ℝ × ℝ | p.1 < 0 ∧ p.2 < 0 ∧
        p.2 < (m4 - ((1 / m5) * m4 - 1) / (m1 * (1 / m5))) * p.1 ∧ m4 * p.1 < p.2} := by
      ext p
      simp only [ThetaL, Set.mem_setOf_eq]
      constructor
      · rintro ⟨a, b, c, d⟩
        exact ⟨a, b, (lt_div_iff_of_neg a).1 c, (div_lt_iff_of_neg a).1 d⟩
      · rintro ⟨a, b, c, d⟩
        exact ⟨a, b, (lt_div_iff_of_neg a).2 c, (div_lt_iff_of_neg a).2 d⟩
    rw [this]
    refine (isOpen_lt continuous_fst continuous_const).and
      ((isOpen_lt continuous_snd continuous_const).and
      ((isOpen_lt continuous_snd (continuous_const.mul continuous_fst)).and
      (isOpen_lt (continuous_const.mul continuous_fst) continuous_snd)))
  · intro θ1 θ4 θ2 θ3 θ5 hT hh
    obtain ⟨ha, hb, hc⟩ := OMA.solve m1 m2 m3 m4 m5 θ1 θ2 θ3 θ4 θ5 h1 h2 h3 h4 h5 hs hs2 hD hh
    obtain ⟨p1, p2, plo, phi⟩ := hT
    simp only at p1 p2 plo phi
    rw [hlo] at plo
    have c1 := (lt_div_iff_of_neg p1).1 plo
    have c2 := (div_lt_iff_of_neg p1).1 phi
    have hapos : 0 < θ4 - m4*θ1 := by linarith
    have c3 : m1 * θ4 < m1 * m4 * θ1 - (m4 - m5) * θ1 := by
      have := mul_lt_mul_of_pos_left c1 h1
      have e : m1 * ((m4 - (m4 - m5) / m1) * θ1) = m1 * m4 * θ1 - (m4 - m5) * θ1 := by
        field_simp
      linarith
    refine ⟨?_, ?_, ?_⟩
    · rw [ha]
      have : m1 * (θ4 - m4 * θ1) / (m4 - m5) < -θ1 := by
        rw [div_lt_iff₀ hDp]; nlinarith
      linarith
    · rw [hb]
      have : 0 < m3 * (θ4 - m4 * θ1) / (m4 - m5) := div_pos (mul_pos h3 hapos) hDp
      linarith
    · rw [hc]
      exact div_neg_of_neg_of_pos (by nlinarith) hDp
