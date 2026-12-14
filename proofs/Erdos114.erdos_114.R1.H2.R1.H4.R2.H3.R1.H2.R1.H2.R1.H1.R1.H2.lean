import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H2_R1_H1_R1
import Mathlib

/-! Swap, reflection, and conjugation preserve the shape bound. -/
noncomputable section
open Metric Set
open scoped ComplexConjugate
namespace EHP
def quinticShapeF (u v : ℂ) : ℂ := -(2+2*(v-u)^2+(u+v-1)^2)/16

def quinticShapeG (u v : ℂ) : ℂ := (u+v-1)*(1-(v-u)^2)/32

def quinticShapeOne (u v : ℂ) : ℂ := (-3+5*(u+v)-10*u*v)/12

def quinticShapeAt (u v : ℂ) : ℂ := u^3*(-3*u^2+5*(u+u*v)-10*v)/12

def quinticShapeValues (u v : ℂ) : Set ℂ :=
  {0,quinticShapeOne u v,quinticShapeAt u v,quinticShapeAt v u}

structure QuinticShapeData (u v : ℂ) : Prop where
  u₀ : ‖u‖≤1
  u₁ : ‖u-1‖≤1
  v₀ : ‖v‖≤1
  v₁ : ‖v-1‖≤1
  uv : ‖u-v‖≤1
  collinear : ∃ b a : ℂ, quinticShapeValues u v ⊆ range (fun t : ℝ => b+a*(t:ℂ))
  diameter : diam (quinticShapeValues u v)≤5/6

def QuinticShapeBoundAt (u v : ℂ) : Prop :=
  17/16*(diam (quinticShapeValues u v)/2)^(1/5:ℝ) <
    max (7/4*Real.sqrt ‖quinticShapeF u v‖) (5/2*‖quinticShapeG u v‖^(1/3:ℝ))

private theorem shape_swap (u v : ℂ) (h : QuinticShapeData u v) :
    QuinticShapeData v u ∧ (QuinticShapeBoundAt v u ↔ QuinticShapeBoundAt u v) := by
  have h₁ : quinticShapeOne v u=quinticShapeOne u v := by unfold quinticShapeOne; ring
  have he : quinticShapeValues v u=quinticShapeValues u v := by
    ext z
    simp only [quinticShapeValues,h₁,mem_insert_iff,mem_singleton_iff]
    tauto
  have hf : quinticShapeF v u=quinticShapeF u v := by unfold quinticShapeF; ring
  have hg : quinticShapeG v u=quinticShapeG u v := by unfold quinticShapeG; ring
  exact ⟨⟨h.v₀,h.v₁,h.u₀,h.u₁,by simpa only [norm_sub_rev v u] using h.uv,
    he.symm ▸ h.collinear,he.symm ▸ h.diameter⟩,by rw [QuinticShapeBoundAt,QuinticShapeBoundAt,hf,hg,he]⟩

private theorem shape_reflect (u v : ℂ) (h : QuinticShapeData u v) :
    QuinticShapeData (1-v) (1-u) ∧ (QuinticShapeBoundAt (1-v) (1-u) ↔ QuinticShapeBoundAt u v) := by
  let O := quinticShapeOne u v
  have hone : quinticShapeOne (1-v) (1-u)=O := by dsimp [O,quinticShapeOne]; ring
  have hx : quinticShapeAt (1-v) (1-u)=O-quinticShapeAt v u := by dsimp [O,quinticShapeOne,quinticShapeAt]; ring
  have hy : quinticShapeAt (1-u) (1-v)=O-quinticShapeAt u v := by dsimp [O,quinticShapeOne,quinticShapeAt]; ring
  have he : quinticShapeValues (1-v) (1-u)=(fun w => O-w) '' quinticShapeValues u v := by
    ext z
    simp only [quinticShapeValues,image_insert_eq,image_singleton,sub_zero,hone,hx,hy,
      show O-quinticShapeOne u v=0 by exact sub_self _,mem_insert_iff,mem_singleton_iff]
    tauto
  have hi : Isometry (fun w : ℂ => O-w) := isometry_iff_dist_eq.mpr fun a b => by
    simp only [dist_eq_norm,show O-a-(O-b)=b-a by ring,norm_sub_rev b a]
  have hd : diam (quinticShapeValues (1-v) (1-u))=diam (quinticShapeValues u v) := he ▸ hi.diam_image _
  have hf : quinticShapeF (1-v) (1-u)=quinticShapeF u v := by unfold quinticShapeF; ring
  have hg : quinticShapeG (1-v) (1-u)= -quinticShapeG u v := by unfold quinticShapeG; ring
  constructor
  · refine ⟨by simpa only [norm_sub_rev (1:ℂ) v] using h.v₁,?_,
      by simpa only [norm_sub_rev (1:ℂ) u] using h.u₁,?_,?_,?_,hd ▸ h.diameter⟩
    · simpa only [show (1:ℂ)-v-1= -v by ring,norm_neg] using h.v₀
    · simpa only [show (1:ℂ)-u-1= -u by ring,norm_neg] using h.u₀
    · simpa only [show (1:ℂ)-v-(1-u)=u-v by ring] using h.uv
    · obtain ⟨b,a,hh⟩ := h.collinear
      refine ⟨O-b,-a,?_⟩
      rw [he]
      rintro _ ⟨w,hw,rfl⟩
      obtain ⟨t,rfl⟩ := hh hw
      exact ⟨t,by ring⟩
  · simp only [QuinticShapeBoundAt,hf,hg,norm_neg,hd]

private theorem shape_conjugate (u v : ℂ) (h : QuinticShapeData u v) :
    QuinticShapeData (conj u) (conj v) ∧
      (QuinticShapeBoundAt (conj u) (conj v) ↔ QuinticShapeBoundAt u v) := by
  have hone (a b : ℂ) : conj (quinticShapeOne a b)=quinticShapeOne (conj a) (conj b) := by
    simp [quinticShapeOne,map_ofNat]
  have hat (a b : ℂ) : conj (quinticShapeAt a b)=quinticShapeAt (conj a) (conj b) := by
    simp [quinticShapeAt,map_ofNat]
  have he : quinticShapeValues (conj u) (conj v)=conj '' quinticShapeValues u v := by
    simp only [quinticShapeValues,Set.image_insert_eq,Set.image_singleton, map_zero,hone,hat]
  have hd : diam (quinticShapeValues (conj u) (conj v))=diam (quinticShapeValues u v) :=
    he ▸ Complex.isometry_conj.diam_image _
  have hf : conj (quinticShapeF u v)=quinticShapeF (conj u) (conj v) := by simp [quinticShapeF,map_ofNat]
  have hg : conj (quinticShapeG u v)=quinticShapeG (conj u) (conj v) := by simp [quinticShapeG,map_ofNat]
  have hnorm (a b : ℂ) : ‖conj a-conj b‖=‖a-b‖ := by rw [←map_sub,Complex.norm_conj]
  have hunit (a : ℂ) : ‖conj a-1‖=‖a-1‖ := by simpa using hnorm a 1
  constructor
  · refine ⟨by simpa using h.u₀,by rw [hunit]; exact h.u₁,by simpa using h.v₀,
      by rw [hunit]; exact h.v₁,by rw [hnorm]; exact h.uv,?_,hd ▸ h.diameter⟩
    obtain ⟨b,a,hh⟩ := h.collinear
    refine ⟨conj b,conj a,?_⟩
    rw [he]
    rintro _ ⟨w,hw,rfl⟩
    obtain ⟨t,rfl⟩ := hh hw
    exact ⟨t,by simp⟩
  · simp only [QuinticShapeBoundAt,←hf,←hg,Complex.norm_conj,hd]

/-- It suffices to verify the ordered, reflected and conjugated source chart.
The inequalities are weak and therefore include all its boundary faces. -/
theorem quintic_shape_of_canonical
    (H : ∀ u v : ℂ, QuinticShapeData u v → u.re≤v.re → u.re+v.re≤1 → 0≤u.im →
      QuinticShapeBoundAt u v) (u v : ℂ) (h : QuinticShapeData u v) : QuinticShapeBoundAt u v := by
  have sign (u v : ℂ) (h : QuinticShapeData u v) (ho : u.re≤v.re) (hs : u.re+v.re≤1) :
      QuinticShapeBoundAt u v := by
    by_cases hi : 0≤u.im
    · exact H u v h ho hs hi
    obtain ⟨hc,he⟩ := shape_conjugate u v h
    exact he.mp (H _ _ hc ho hs (by simpa only [Complex.conj_im] using neg_nonneg.mpr (le_of_not_ge hi)))
  have side (u v : ℂ) (h : QuinticShapeData u v) (ho : u.re≤v.re) : QuinticShapeBoundAt u v := by
    by_cases hs : u.re+v.re≤1
    · exact sign u v h ho hs
    obtain ⟨hr,he⟩ := shape_reflect u v h
    apply he.mp (sign _ _ hr ?_ ?_)
    · simp only [Complex.sub_re,Complex.one_re]; linarith
    · simp only [Complex.sub_re,Complex.one_re]; linarith
  by_cases ho : u.re≤v.re
  · exact side u v h ho
  obtain ⟨hw,he⟩ := shape_swap u v h
  exact he.mp (side v u hw (le_of_not_ge ho))

theorem quintic_shape_rectangle {u v : ℂ} (h : QuinticShapeData u v) (hi : 0≤u.im) :
    (0≤u.re ∧ u.re≤1) ∧ (0≤u.im ∧ u.im≤1) ∧ (0≤v.re ∧ v.re≤1) ∧ (-1≤v.im ∧ v.im≤1) := by
  have real_part (z : ℂ) (h₀ : ‖z‖≤1) (h₁ : ‖z-1‖≤1) : 0≤z.re ∧ z.re≤1 := by
    have hs := abs_le.mp ((Complex.abs_re_le_norm (z-1)).trans h₁)
    simp only [Complex.sub_re,Complex.one_re] at hs
    exact ⟨by linarith only [hs.1],(le_abs_self z.re).trans ((Complex.abs_re_le_norm z).trans h₀)⟩
  exact ⟨real_part u h.u₀ h.u₁,⟨hi,(le_abs_self u.im).trans ((Complex.abs_im_le_norm u).trans h.u₀)⟩,
    real_part v h.v₀ h.v₁,abs_le.mp ((Complex.abs_im_le_norm v).trans h.v₀)⟩


end EHP

theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro h u v hs
  have h' : ∀ x y, EHP.QuinticShapeData x y → x.re≤y.re → x.re+y.re≤1 → 0≤x.im →
      EHP.QuinticShapeBoundAt x y := by
    intro x y hx hxy hsum hsign
    exact h x y ⟨hx.u₀,hx.u₁,hx.v₀,hx.v₁,hx.uv,hx.collinear,hx.diameter⟩ hxy hsum hsign
  exact EHP.quintic_shape_of_canonical h' u v
    ⟨hs.1,hs.2.1,hs.2.2.1,hs.2.2.2.1,hs.2.2.2.2.1,hs.2.2.2.2.2.1,hs.2.2.2.2.2.2⟩
