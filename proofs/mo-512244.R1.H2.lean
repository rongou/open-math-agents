import OMAReductions.R_mo_512244_R1

open Function OMA.S_mo_512244

namespace OMA.H2sol

theorem sq_mul_iff {p : ℕ} [Fact p.Prime] {c x : ZMod p}
    (hc : c ≠ 0) (hs : IsSquare c) : IsSquare (c * x) ↔ IsSquare x := by
  refine ⟨fun h ↦ ?_, hs.mul⟩
  have hdiv := h.div hs
  rw [mul_comm, mul_div_cancel_right₀ _ hc] at hdiv
  exact hdiv

theorem nsq_mul_iff {p : ℕ} [Fact p.Prime] {c x : ZMod p}
    (hc : ¬ IsSquare c) (hx : x ≠ 0) : IsSquare (c * x) ↔ ¬ IsSquare x := by
  have hc0 : c ≠ 0 := fun h ↦ hc (h.symm ▸ IsSquare.zero)
  have hcp : c ^ (p / 2) = -1 :=
    (ZMod.pow_div_two_eq_neg_one_or_one p hc0).resolve_left
      (fun h ↦ hc ((ZMod.euler_criterion p hc0).mpr h))
  have hne : (-1 : ZMod p) ≠ 1 := by
    intro he
    exact hc ((ZMod.euler_criterion p hc0).mpr (hcp.trans he))
  rw [ZMod.euler_criterion p (mul_ne_zero hc0 hx), ZMod.euler_criterion p hx, mul_pow, hcp]
  rcases ZMod.pow_div_two_eq_neg_one_or_one p hx with he | he <;> simp [he, hne]

theorem qm_sq {p : ℕ} {a b x : ZMod p} (hx : IsSquare x) :
    quadraticMap a b x = a * x := by
  simp only [quadraticMap, if_pos hx]

theorem qm_nsq {p : ℕ} {a b x : ZMod p} (hx : ¬ IsSquare x) :
    quadraticMap a b x = b * x := by
  simp only [quadraticMap, if_neg hx]

theorem mixed {p : ℕ} [Fact p.Prime] {a b x y : ZMod p} (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : IsSquare a ↔ IsSquare b) (hx : IsSquare x) (hy : ¬ IsSquare y)
    (h : a * x = b * y) : False := by
  have hy0 : y ≠ 0 := fun e ↦ hy (by rw [e]; exact IsSquare.zero)
  by_cases hsa : IsSquare a
  · have hsb := hab.mp hsa
    have h1 : IsSquare (b * y) := by
      rw [← h]
      exact hsa.mul hx
    exact hy ((sq_mul_iff hb hsb).mp h1)
  · have hsb : ¬ IsSquare b := fun e ↦ hsa (hab.mpr e)
    have hx0 : x ≠ 0 := by
      intro e
      rw [e, mul_zero] at h
      exact hy0 ((mul_eq_zero.mp h.symm).resolve_left hb)
    have h1 : IsSquare (a * x) := by
      rw [h]
      exact (nsq_mul_iff hsb hy0).mpr hy
    exact (nsq_mul_iff hsa hx0).mp h1 hx

end OMA.H2sol

theorem OMA.solution : OMA.R_mo_512244_R1.H2 := by
  intro p hp hp2 a b
  haveI := Fact.mk hp
  haveI : NeZero p := ⟨hp.ne_zero⟩
  constructor
  · intro hf
    have h0 : quadraticMap a b (0 : ZMod p) = 0 := by
      rw [OMA.H2sol.qm_sq (a := a) (b := b) (IsSquare.zero : IsSquare (0 : ZMod p)), mul_zero]
    have ha : a ≠ 0 := by
      intro ha
      have h1 : quadraticMap a b (1 : ZMod p) = quadraticMap a b 0 := by
        rw [h0, OMA.H2sol.qm_sq (a := a) (b := b) (IsSquare.one : IsSquare (1 : ZMod p)),
          ha, zero_mul]
      exact one_ne_zero (hf.1 h1)
    have hchar : ringChar (ZMod p) ≠ 2 := by
      rw [ZMod.ringChar_zmod_n]
      omega
    have hb : b ≠ 0 := by
      intro hb
      obtain ⟨n, hn⟩ := FiniteField.exists_nonsquare hchar
      have h1 : quadraticMap a b n = quadraticMap a b 0 := by
        rw [h0, OMA.H2sol.qm_nsq (a := a) (b := b) hn, hb, zero_mul]
      have hn0 : n = 0 := hf.1 h1
      exact hn (by rw [hn0]; exact IsSquare.zero)
    refine ⟨ha, hb, ?_⟩
    by_contra hcl
    have hy : ¬ IsSquare (a / b) := by
      intro hs
      have hy0 : a / b ≠ 0 := div_ne_zero ha hb
      have h2 := OMA.H2sol.sq_mul_iff (x := b) hy0 hs
      rw [div_mul_cancel₀ a hb] at h2
      exact hcl h2
    have h1 : quadraticMap a b (a / b) = quadraticMap a b 1 := by
      rw [OMA.H2sol.qm_nsq (a := a) (b := b) hy,
        OMA.H2sol.qm_sq (a := a) (b := b) (IsSquare.one : IsSquare (1 : ZMod p)),
        mul_one, mul_div_cancel₀ a hb]
    exact hy (by rw [hf.1 h1]; exact IsSquare.one)
  · rintro ⟨ha, hb, hab⟩
    have hi : Injective (quadraticMap a b) := by
      intro x y hxy
      by_cases hx : IsSquare x <;> by_cases hy : IsSquare y
      · rw [OMA.H2sol.qm_sq hx, OMA.H2sol.qm_sq hy] at hxy
        exact mul_left_cancel₀ ha hxy
      · rw [OMA.H2sol.qm_sq hx, OMA.H2sol.qm_nsq hy] at hxy
        exact (OMA.H2sol.mixed ha hb hab hx hy hxy).elim
      · rw [OMA.H2sol.qm_nsq hx, OMA.H2sol.qm_sq hy] at hxy
        exact (OMA.H2sol.mixed ha hb hab hy hx hxy.symm).elim
      · rw [OMA.H2sol.qm_nsq hx, OMA.H2sol.qm_nsq hy] at hxy
        exact mul_left_cancel₀ hb hxy
    exact ⟨hi, Finite.injective_iff_surjective.mp hi⟩
