import OMAStatements.S_mo_469790
import Mathlib
-- Credit: @pankajarm
open Set
open scoped ContDiff

namespace OMA.X170w3A

open OMA.S_mo_469790

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Coordinates n) M]

theorem shift_heat (g : Coefficients n M) (T : ℝ) (u : ℝ → M → ℝ)
    (hu : PositiveHeat g 0 T u) (ε : ℝ) (hε : ε ∈ Ioo 0 T) :
    SmoothInitialHeat g (T - ε) (fun s x => u (s + ε) x) := by
  refine ⟨-ε, by linarith [hε.1], ?_, ?_⟩
  · intro x t ht
    have ht' : t + ε ∈ Ioo 0 T := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    refine ⟨(hu.1 x (t + ε) ht').1, ?_⟩
    have h2 := (hu.1 x (t + ε) ht').2
    rw [deriv_comp_add_const (f := fun s => u s x)]
    exact h2
  · intro x
    have hc := hu.2 x
    have hmap : ContDiff ℝ ∞ (fun p : ℝ × Coordinates n => (p.1 + ε, p.2)) := by fun_prop
    have := hc.comp hmap.contDiffOn (s := Ioo (-ε) (T - ε) ×ˢ (chartAt (Coordinates n) x).target)
      (by
        rintro ⟨t, z⟩ ⟨ht, hz⟩
        exact ⟨⟨by simp; linarith [ht.1], by simp; linarith [ht.2]⟩, hz⟩)
    exact this

theorem slice_smooth (g : Coefficients n M) (T : ℝ) (u : ℝ → M → ℝ)
    (hu : PositiveHeat g 0 T u) (ε : ℝ) (hε : ε ∈ Ioo 0 T) (x : M) :
    ContDiffOn ℝ ∞ (chartValue (n := n) u x ε) (chartAt (Coordinates n) x).target := by
  have hc := hu.2 x
  have hmap : ContDiff ℝ ∞ (fun z : Coordinates n => (ε, z)) := by fun_prop
  have := hc.comp hmap.contDiffOn (s := (chartAt (Coordinates n) x).target)
    (by intro z hz; exact ⟨hε, hz⟩)
  exact this

theorem limit_left (f b : ℝ → ℝ) (t : ℝ) (ht : 0 < t) (hf : ContinuousAt f t)
    (hb : ContinuousAt b t) (h : ∀ s ∈ Ioo 0 t, f s ≤ b s) : f t ≤ b t := by
  have hev : ∀ᶠ s in nhdsWithin t (Iio t), f s ≤ b s := by
    have : Ioo 0 t ∈ nhdsWithin t (Iio t) := Ioo_mem_nhdsLT ht
    filter_upwards [this] with s hs using h s hs
  exact le_of_tendsto_of_tendsto (hf.tendsto.mono_left nhdsWithin_le_nhds)
    (hb.tendsto.mono_left nhdsWithin_le_nhds) hev

theorem liyau_part (g : Coefficients n M) (T : ℝ) (u : ℝ → M → ℝ)
    (hu : PositiveHeat g 0 T u) (potential : ℝ → ℝ) (α : ℝ) (bound : ℝ → ℝ)
    (hb : ContinuousOn bound (Ioi 0))
    (H : ∀ T' w, SmoothInitialHeat g T' w → ∀ x t, t ∈ Ioo 0 T' →
        liYauQuantity g potential α w x t t ≤ bound t) :
    ∀ x t, t ∈ Ioo 0 T → liYauQuantity g potential α u x t t ≤ bound t := by
  intro x t ht
  set Q := gradientNormSq g (fun s y => potential (u s y)) x t -
    α * deriv (fun s => potential (u s x)) t with hQ
  have key : ∀ s ∈ Ioo 0 t, s * Q ≤ bound s := by
    intro s hs
    have hε : t - s ∈ Ioo 0 T := ⟨by linarith [hs.2], by linarith [hs.1, ht.2]⟩
    have h1 := H (T - (t - s)) _ (shift_heat g T u hu (t - s) hε) x s
      ⟨hs.1, by linarith [hs.2, ht.2]⟩
    have e : liYauQuantity g potential α (fun r y => u (r + (t - s)) y) x s s =
        s * (gradientNormSq g (fun r y => potential (u r y)) x (s + (t - s)) -
          α * deriv (fun r => potential (u r x)) (s + (t - s))) := by
      unfold liYauQuantity
      rw [deriv_comp_add_const (f := fun r => potential (u r x))]
      rfl
    rw [e, show s + (t - s) = t by ring] at h1
    exact h1
  have := limit_left (fun s => s * Q) bound t ht.1 (by fun_prop)
    (hb.continuousAt (Ioi_mem_nhds ht.1)) key
  exact this

theorem ham_part (g : Coefficients n M) (T : ℝ) (u : ℝ → M → ℝ)
    (hu : PositiveHeat g 0 T u) (correction : ℝ → ℝ → ℝ)
    (hc : ∀ value > 0, ContinuousOn (fun s => correction s value) (Ioi 0))
    (H : ∀ T' w, SmoothInitialHeat g T' w → ∀ x t, t ∈ Ioo 0 T' → ∀ v,
        0 ≤ hamiltonQuantity g correction w x t t v) :
    ∀ x t, t ∈ Ioo 0 T → ∀ v, 0 ≤ hamiltonQuantity g correction u x t t v := by
  intro x t ht v
  have hpos : 0 < u t x := (hu.1 x t ht).1
  let F : ℝ → ℝ := fun c => ∑ i, ∑ j, v i * v j *
    (hessian g u x t i j - partialIn (chartValue (n := n) u x t) i (center (n := n) x) *
      partialIn (chartValue (n := n) u x t) j (center (n := n) x) / u t x +
      c * g x (center (n := n) x) i j)
  have hF : Continuous F := by fun_prop
  have key : ∀ s ∈ Ioo 0 t, (fun _ => (0 : ℝ)) s ≤ F (correction s (u t x)) := by
    intro s hs
    have hε : t - s ∈ Ioo 0 T := ⟨by linarith [hs.2], by linarith [hs.1, ht.2]⟩
    have h1 := H (T - (t - s)) _ (shift_heat g T u hu (t - s) hε) x s
      ⟨hs.1, by linarith [hs.2, ht.2]⟩ v
    have e : hamiltonQuantity g correction (fun r y => u (r + (t - s)) y) x s s v =
        hamiltonQuantity g correction u x (s + (t - s)) s v := rfl
    rw [e, show s + (t - s) = t by ring] at h1
    exact h1
  have hcont : ContinuousAt (fun s => F (correction s (u t x))) t :=
    hF.continuousAt.comp ((hc (u t x) hpos).continuousAt (Ioi_mem_nhds ht.1))
  have := limit_left (fun _ => (0 : ℝ)) (fun s => F (correction s (u t x))) t ht.1
    continuousAt_const hcont key
  exact this

theorem full (g : Coefficients n M) (T : ℝ) (u : ℝ → M → ℝ) (hu : PositiveHeat g 0 T u) :
    (∀ ε ∈ Ioo 0 T,
      SmoothInitialHeat g (T - ε) (fun s x => u (s + ε) x) ∧
      ∀ x, ContDiffOn ℝ ∞ (chartValue (n := n) u x ε) (chartAt (Coordinates n) x).target) ∧
    (∀ (potential : ℝ → ℝ) (α : ℝ) (bound : ℝ → ℝ),
      ContinuousOn bound (Ioi 0) →
      (∀ T' w, SmoothInitialHeat g T' w → ∀ x t, t ∈ Ioo 0 T' →
        liYauQuantity g potential α w x t t ≤ bound t) →
      ∀ x t, t ∈ Ioo 0 T → liYauQuantity g potential α u x t t ≤ bound t) ∧
    (∀ correction : ℝ → ℝ → ℝ,
      (∀ value > 0, ContinuousOn (fun s => correction s value) (Ioi 0)) →
      (∀ T' w, SmoothInitialHeat g T' w → ∀ x t, t ∈ Ioo 0 T' → ∀ v,
        0 ≤ hamiltonQuantity g correction w x t t v) →
      ∀ x t, t ∈ Ioo 0 T → ∀ v, 0 ≤ hamiltonQuantity g correction u x t t v) ∧
    ((∀ T' w, SmoothInitialHeat g T' w → ∀ x t, t ∈ Ioo 0 T' → ∀ v,
      0 ≤ hamiltonQuantity g (fun s value => value / (2 * s)) w x t t v) →
      ∀ x t, t ∈ Ioo 0 T → ∀ v,
        0 ≤ hamiltonQuantity g (fun s value => value / (2 * s)) u x t t v) := by
  refine ⟨fun ε hε => ⟨shift_heat g T u hu ε hε, slice_smooth g T u hu ε hε⟩,
    fun p α b hb H => liyau_part g T u hu p α b hb H,
    fun c hc H => ham_part g T u hu c hc H, fun H => ham_part g T u hu _ ?_ H⟩
  intro value _ s hs
  have : (2 * s) ≠ 0 := by have := (show (0:ℝ) < s from hs); positivity
  exact (continuousAt_const.div (continuousAt_const.mul continuousAt_id) this).continuousWithinAt

end OMA.X170w3A

theorem OMA.solution : type_of% @OMA.S_mo_469790.main := by
  intro n M _ _ g T u hu
  exact OMA.X170w3A.full g T u hu
