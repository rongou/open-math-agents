import OMAStatements.S_mo_406661
import Mathlib
-- Credit: @pankajarm

namespace OMA.W406
open OMA.S_mo_406661

theorem L1 {J : Type*} (v : lp (fun _ : J => ℂ) 2) : ∑' i, ‖v i‖ ^ 2 = ‖v‖ ^ 2 := by
  have h := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) v
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h
  rw [h]

theorem L2 {J : Type*} (v w : lp (fun _ : J => ℂ) 2) :
    inner ℂ v w = ∑' i, star (v i) * w i := by
  rw [lp.inner_eq_tsum]
  congr 1
  funext i
  rw [RCLike.inner_apply']
  rfl

theorem phase {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {u w : E}
    (hu : ‖u‖ = 1) (hw : ‖w‖ = 1) (h : ‖inner ℂ u w‖ = 1) :
    ∃ a : ℂ, ‖a‖ = 1 ∧ w = a • u := by
  have hu0 : u ≠ 0 := by rintro rfl; simp at hu
  have hw0 : w ≠ 0 := by rintro rfl; simp at hw
  obtain ⟨r, -, hr⟩ := (norm_inner_eq_norm_iff (𝕜 := ℂ) hu0 hw0).1 (by rw [h, hu, hw]; norm_num)
  refine ⟨r, ?_, hr⟩
  have := congrArg norm hr
  rw [norm_smul, hu, hw] at this
  linarith

end OMA.W406

namespace OMA.W406
open OMA.S_mo_406661

universe u

theorem bwd (X : Type u) (f : X → X → ℝ) (H : Type u) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (p : UnitVec H → X)
    (hR : Represents f p) (hL : RayLaws f) :
    (∀ x y, f x y = 1 ↔ x = y) ∧ Frame f := by
  refine ⟨hL.2.2.1, ?_⟩
  obtain ⟨w, e, he⟩ := exists_hilbertBasis ℂ H
  have en : ∀ i, ‖e i‖ = 1 := fun i => e.orthonormal.1 i
  let rep : X → UnitVec H := fun x => Classical.choose (hR.1 x)
  have rep_spec : ∀ x, p (rep x) = x := fun x => Classical.choose_spec (hR.1 x)
  refine ⟨w, fun i => p ⟨e i, en i⟩, fun x i => e.repr (rep x).val i, ?_, ?_, ?_, ?_⟩
  · intro x i
    show ‖e.repr (rep x).val i‖ = _
    rw [e.repr_apply_apply]
    have := hR.2.1 ⟨e i, en i⟩ (rep x)
    rw [rep_spec] at this
    exact this.symm
  · intro x
    refine ⟨(e.repr (rep x).val).2, ?_⟩
    rw [L1, LinearIsometryEquiv.norm_map, (rep x).2]
    norm_num
  · intro x y
    have := hR.2.1 (rep x) (rep y)
    rw [rep_spec, rep_spec] at this
    rw [this, ← e.repr.inner_map_map, L2]
  · intro d hd hs
    let D : lp (fun _ : w => ℂ) 2 := ⟨d, hd⟩
    have hD : ‖D‖ = 1 := by
      have := L1 D
      have h2 : ‖D‖ ^ 2 = 1 := by rw [← this]; exact hs
      have := norm_nonneg D
      nlinarith
    let v : UnitVec H := ⟨e.repr.symm D, by rw [LinearIsometryEquiv.norm_map, hD]⟩
    refine ⟨p v, ?_⟩
    have h1 := hR.2.1 (rep (p v)) v
    rw [rep_spec, (hL.2.2.1 _ _).2 rfl] at h1
    have h2 : inner ℂ (rep (p v)).val v.val = inner ℂ (e.repr (rep (p v)).val) D := by
      rw [← e.repr.inner_map_map]
      simp [v]
    rw [h2, L2] at h1
    exact h1.symm

end OMA.W406

namespace OMA.W406
open OMA.S_mo_406661

universe u

theorem fwd (X : Type u) (f : X → X → ℝ) (hinj : ∀ x y, f x y = 1 ↔ x = y) (hF : Frame f) :
    ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
      (_ : CompleteSpace H) (p : UnitVec H → X), Represents f p ∧ RayLaws f := by
  obtain ⟨I, basis, c, -, hb, hc, hd⟩ := hF
  let cv : X → lp (fun _ : I => ℂ) 2 := fun x => ⟨c x, (hb x).1⟩
  have ncv : ∀ x, ‖cv x‖ = 1 := by
    intro x
    have h1 := L1 (cv x)
    have h2 : ‖cv x‖ ^ 2 = 1 := by rw [← h1]; exact (hb x).2
    have := norm_nonneg (cv x)
    nlinarith
  have fcv : ∀ x y, f x y = ‖inner ℂ (cv x) (cv y)‖ := by
    intro x y; rw [hc, L2]
  have ex : ∀ u : UnitVec (lp (fun _ : I => ℂ) 2), ∃ x, ‖inner ℂ (cv x) u.val‖ = 1 := by
    intro u
    have hs : ∑' i, ‖u.val i‖ ^ 2 = 1 := by rw [L1, u.2]; norm_num
    obtain ⟨x, hx⟩ := hd u.val u.val.2 hs
    exact ⟨x, by rw [L2]; exact hx⟩
  let p : UnitVec (lp (fun _ : I => ℂ) 2) → X := fun u => Classical.choose (ex u)
  have pspec : ∀ u, ‖inner ℂ (cv (p u)) u.val‖ = 1 := fun u => Classical.choose_spec (ex u)
  have ph : ∀ u : UnitVec (lp (fun _ : I => ℂ) 2), ∃ a : ℂ, ‖a‖ = 1 ∧ u.val = a • cv (p u) :=
    fun u => phase (ncv _) u.2 (pspec u)
  have key : ∀ u v, f (p u) (p v) = ‖inner ℂ u.val v.val‖ := by
    intro u v
    obtain ⟨a, ha, hu⟩ := ph u
    obtain ⟨b, hb', hv⟩ := ph v
    rw [hu, hv, inner_smul_left, inner_smul_right, norm_mul, norm_mul, Complex.norm_conj,
      ha, hb', fcv]
    ring
  have pcv : ∀ x, p ⟨cv x, ncv x⟩ = x := by
    intro x
    apply (hinj _ _).1
    rw [fcv]
    exact pspec _
  refine ⟨lp (fun _ : I => ℂ) 2, inferInstance, inferInstance, inferInstance, p, ⟨?_, key, ?_⟩,
    ⟨?_, ?_, hinj, ?_⟩⟩
  · intro x; exact ⟨_, pcv x⟩
  · intro u v
    constructor
    · intro h
      obtain ⟨a, ha, hu⟩ := ph u
      obtain ⟨b, hb', hv⟩ := ph v
      have ha0 : a ≠ 0 := by rintro rfl; simp at ha
      refine ⟨b / a, by
        intro h0; rw [div_eq_zero_iff] at h0; rcases h0 with h0 | h0 <;> simp_all, ?_⟩
      rw [hv, hu, h, smul_smul, div_mul_cancel₀ _ ha0]
    · rintro ⟨a, -, ha⟩
      apply (hinj _ _).1
      have hna : ‖a‖ = 1 := by
        have := congrArg norm ha
        rw [norm_smul, u.2, v.2] at this
        linarith
      rw [key, ha, inner_smul_right, norm_mul, hna, inner_self_eq_norm_sq_to_K, u.2]
      simp
  · intro x y
    rw [fcv]
    refine ⟨norm_nonneg _, ?_⟩
    have := norm_inner_le_norm (𝕜 := ℂ) (cv x) (cv y)
    rw [ncv, ncv] at this
    linarith
  · intro x y
    rw [fcv, fcv, norm_inner_symm]
  · intro x y h0 a b ha hb hab
    rw [fcv, norm_eq_zero] at h0
    have h0' : inner ℂ (cv y) (cv x) = 0 := by
      rw [← inner_conj_symm, h0]; simp
    set W := (a : ℂ) • cv x + (b : ℂ) • cv y with hW
    have nW : ‖W‖ = 1 := by
      have h1 := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero ((a : ℂ) • cv x)
        ((b : ℂ) • cv y) (by rw [inner_smul_left, inner_smul_right, h0]; simp)
      rw [norm_smul, norm_smul, ncv, ncv, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg ha.1, Real.norm_of_nonneg hb.1] at h1
      have h2 : ‖W‖ ^ 2 = 1 := by nlinarith
      have := norm_nonneg W
      nlinarith
    refine ⟨p ⟨W, nW⟩, ?_, ?_⟩
    · conv_lhs => rw [← pcv x]
      rw [key]
      simp only [hW, inner_add_right, inner_smul_right, h0, inner_self_eq_norm_sq_to_K, ncv]
      simp [Real.norm_of_nonneg ha.1]
    · conv_lhs => rw [← pcv y]
      rw [key]
      simp only [hW, inner_add_right, inner_smul_right, h0', inner_self_eq_norm_sq_to_K, ncv]
      simp [Real.norm_of_nonneg hb.1]

end OMA.W406

theorem OMA.solution : type_of% @OMA.S_mo_406661.main := by
  intro X f
  constructor
  · rintro ⟨h1, h2⟩
    exact OMA.W406.fwd X f h1 h2
  · rintro ⟨H, i1, i2, i3, p, hR, hL⟩
    exact OMA.W406.bwd X f H p hR hL
