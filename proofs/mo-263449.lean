import OMAStatements.S_mo_263449

open OMA.S_mo_263449

namespace OMA.P_mo_263449

open Submodule

theorem rank_one_commute {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (e : H →L[ℂ] H) (v : H) (h : ∀ x, e x ∈ ℂ ∙ v)
    (a b : H →L[ℂ] H) : Commute (e * a * e) (e * b * e) := by
  choose c hc using fun x => Submodule.mem_span_singleton.mp (h x)
  have key : ∀ T : H →L[ℂ] H, ∀ x, (e * T * e) x = (c x * c (T v)) • v := by
    intro T x
    show e (T (e x)) = _
    rw [← hc x, map_smul, map_smul, ← hc (T v), smul_smul]
  show (e * a * e) * (e * b * e) = (e * b * e) * (e * a * e)
  ext x
  show (e * a * e) ((e * b * e) x) = (e * b * e) ((e * a * e) x)
  rw [key b x, key a x, map_smul, map_smul, key a v, key b v, smul_smul, smul_smul]
  congr 1
  ring

theorem no_rank_one {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (R : VonNeumannAlgebra H) (hR : IsTypeIIorIII R)
    (e : H →L[ℂ] H) (he : e ∈ R) (hp : IsStarProjection e) (hne : e ≠ 0) (v : H)
    (h : ∀ x, e x ∈ ℂ ∙ v) : False := by
  obtain ⟨a, -, b, -, hab⟩ := hR.1 e he hp hne
  exact hab (rank_one_commute e v h a b)

end OMA.P_mo_263449

open OMA.P_mo_263449 in
theorem OMA.solution : type_of% @OMA.S_mo_263449.main := by
  intro H _ _ _ hb R hR η hinj p
  have hpdef : p = (ℂ ∙ η)ᗮ.starProjection := rfl
  clear_value p
  obtain ⟨b⟩ := hb
  have h10 : (1 : H →L[ℂ] H) ≠ 0 := by
    intro h
    have := congrArg (fun f : H →L[ℂ] H => f (b 0)) h
    simp only [ContinuousLinearMap.one_apply, ContinuousLinearMap.zero_apply] at this
    exact b.orthonormal.ne_zero 0 this
  have hη : η ≠ 0 := by
    intro h0
    apply h10
    have := @hinj 1 0 (by simp [h0])
    simpa using congrArg Subtype.val this
  have hP : IsStarProjection p := by rw [hpdef]; exact isStarProjection_starProjection
  have hpz : ∀ z, p z = 0 ↔ z ∈ ℂ ∙ η := by
    intro z
    rw [hpdef, Submodule.starProjection_apply_eq_zero_iff, Submodule.orthogonal_orthogonal]
  have hpη : p η = 0 := (hpz η).2 (Submodule.mem_span_singleton_self η)
  have hpfix : ∀ x, inner ℂ η x = 0 → p x = x := by
    intro x hx
    rw [hpdef, Submodule.starProjection_eq_self_iff]
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.mpr hx
  have hrange : ∀ (q : H →L[ℂ] H), IsStarProjection q → ∀ x, x ∈ q.range → q x = x := by
    intro q hq x hx
    obtain ⟨y, rfl⟩ := hx
    exact congrArg (fun f : H →L[ℂ] H => f y) hq.isIdempotentElem.eq
  refine ⟨hP, ?_, ?_, ?_, ?_⟩
  · intro hpR
    refine no_rank_one R hR (1 - p) (sub_mem (one_mem R) hpR) hP.one_sub ?_ η ?_
    · intro h
      have := congrArg (fun f : H →L[ℂ] H => f η) h
      simp [hpη, hη] at this
    · intro x
      exact (hpz _).1 (congrArg (fun f : H →L[ℂ] H => f x) hP.mul_one_sub_self)
  · intro q hqR hq hle
    by_contra hne
    have hqp : q * p = p := by
      ext x
      exact hrange q hq _ (hle ⟨x, rfl⟩)
    have hpq : p * q = p := by
      have h1 := congrArg star hqp
      rwa [star_mul, hP.isSelfAdjoint.star_eq, hq.isSelfAdjoint.star_eq] at h1
    refine no_rank_one R hR (1 - q) (sub_mem (one_mem R) hqR) hq.one_sub ?_ η ?_
    · intro h
      exact hne (sub_eq_zero.mp h).symm
    · intro x
      have h0 : p * (1 - q) = 0 := by rw [mul_sub, mul_one, hpq, sub_self]
      exact (hpz _).1 (congrArg (fun f : H →L[ℂ] H => f x) h0)
  · intro q hqR hq hq0
    by_contra hcon
    push_neg at hcon
    obtain ⟨y, hy⟩ : ∃ y, q y ≠ 0 := by
      by_contra hall
      push_neg at hall
      exact hq0 (ContinuousLinearMap.ext hall)
    set w := q y with hw
    by_cases hηw : inner ℂ η w = 0
    · exact hcon w hy ⟨w, hpfix w hηw⟩ ⟨y, rfl⟩
    refine no_rank_one R hR q hqR hq hq0 w ?_
    intro x
    set z := inner ℂ η w • q x - inner ℂ η (q x) • w with hz
    have hzq : z ∈ q.range := ⟨inner ℂ η w • x - inner ℂ η (q x) • y, by
      rw [map_sub, map_smul, map_smul, hz, hw]; rfl⟩
    have hzη : inner ℂ η z = 0 := by
      rw [hz, inner_sub_right, inner_smul_right, inner_smul_right, mul_comm, sub_self]
    have hz0 : z = 0 := by
      by_contra hz0
      exact hcon z hz0 ⟨z, hpfix z hzη⟩ hzq
    rw [hz, sub_eq_zero] at hz0
    refine Submodule.mem_span_singleton.mpr ⟨(inner ℂ η w)⁻¹ * inner ℂ η (q x), ?_⟩
    rw [mul_smul, ← hz0, inv_smul_smul₀ hηw]
  · intro q hqR hq hq0 hq1 hcomm
    have h1 : p (q η) = 0 := by
      have := congrArg (fun f : H →L[ℂ] H => f η) hcomm.eq
      change p (q η) = q (p η) at this
      rw [this, hpη, map_zero]
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp ((hpz _).1 h1)
    have hidem : q (q η) = q η := congrArg (fun f : H →L[ℂ] H => f η) hq.isIdempotentElem.eq
    rw [← hc, map_smul, ← hc, smul_smul, ← sub_eq_zero, ← sub_smul, smul_eq_zero] at hidem
    have hcc : c * c = c := by
      rcases hidem with h | h
      · exact sub_eq_zero.mp h
      · exact absurd h hη
    have hc01 : c = 0 ∨ c = 1 := by
      have : c * (c - 1) = 0 := by rw [mul_sub, mul_one, hcc, sub_self]
      rcases mul_eq_zero.mp this with h | h
      · exact Or.inl h
      · exact Or.inr (sub_eq_zero.mp h)
    rcases hc01 with rfl | rfl
    · apply hq0
      have := @hinj ⟨q, hqR⟩ 0 (by simp [← hc])
      simpa using congrArg Subtype.val this
    · apply hq1
      have := @hinj ⟨q, hqR⟩ 1 (by simp [← hc])
      simpa using congrArg Subtype.val this
