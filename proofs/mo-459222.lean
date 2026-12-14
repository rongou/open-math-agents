import OMAStatements.S_mo_459222

/- Crux. For every G : Type with [Group G] and every φ : G → ℂ with
φ 1 = 1 and PositiveDefinite φ, define the form B on MonoidAlgebra ℂ G by
B(a,b) = ∑ x ∈ a.coeff.support, ∑ y ∈ b.coeff.support,
  star (a.coeff x) * b.coeff y * φ (x⁻¹ * y). Then B
satisfies, for every a b : MonoidAlgebra ℂ G, star (B(a,b)) = B(b,a),
and for every a : MonoidAlgebra ℂ G, 0 ≤ (B(a,a)).re. -/

open scoped BigOperators
open OMA.S_mo_459222
open UniformSpace

namespace OMA

noncomputable section

variable {G : Type} [Group G]

private theorem coeff_inv {φ : G → ℂ} (h₁ : φ 1 = 1)
    (hp : PositiveDefinite φ) (g : G) : star (φ g) = φ g⁻¹ := by
  have ha := (hp 2 ![1, g] ![1, 1]).1
  have hb := (hp 2 ![1, g] ![1, Complex.I]).1
  simp [Fin.sum_univ_two, h₁, Complex.add_im] at ha
  simp [Fin.sum_univ_two, h₁, Complex.add_im, Complex.mul_im, Complex.mul_re,
    Complex.star_def] at hb
  apply Complex.ext
  · simp only [Complex.star_def, Complex.conj_re]
    linarith
  · simp only [Complex.star_def, Complex.conj_im]
    linarith

private def omega (φ : G → ℂ) : MonoidAlgebra ℂ G →ₗ[ℂ] ℂ :=
  (Finsupp.linearCombination ℂ φ).comp (MonoidAlgebra.coeffLinearEquiv ℂ).toLinearMap

private theorem omega_single (φ : G → ℂ) (g : G) (c : ℂ) :
    omega φ (MonoidAlgebra.single g c) = c * φ g := by
  exact Finsupp.linearCombination_single (v := φ) ℂ c g

private def daggerCoeff (g : G) : ℂ →ₛₗ[starRingEnd ℂ] MonoidAlgebra ℂ G where
  toFun c := MonoidAlgebra.single g⁻¹ (star c)
  map_add' x y := by
    rw [star_add, MonoidAlgebra.single_add]
  map_smul' c x := by
    change MonoidAlgebra.single g⁻¹ (star (c * x)) = star c • MonoidAlgebra.single g⁻¹ (star x)
    rw [star_mul, MonoidAlgebra.smul_single', mul_comm]

private def dagger : MonoidAlgebra ℂ G →ₛₗ[starRingEnd ℂ] MonoidAlgebra ℂ G :=
  (Finsupp.lsum ℂ daggerCoeff).comp (MonoidAlgebra.coeffLinearEquiv ℂ).toLinearMap

private theorem dagger_single (g : G) (c : ℂ) :
    dagger (MonoidAlgebra.single g c) = MonoidAlgebra.single g⁻¹ (star c) :=
  Finsupp.lsum_single ℂ daggerCoeff g c

private theorem dagger_apply (a : MonoidAlgebra ℂ G) :
    dagger a = ∑ g ∈ a.coeff.support, MonoidAlgebra.single g⁻¹ (star (a.coeff g)) := rfl

private theorem sum_basis (a : MonoidAlgebra ℂ G) :
    (∑ g ∈ a.coeff.support, MonoidAlgebra.single g (a.coeff g)) = a :=
  MonoidAlgebra.sum_coeff_single a

private def form (φ : G → ℂ) (a b : MonoidAlgebra ℂ G) : ℂ :=
  omega φ (dagger a * b)

private theorem form_sum {ι κ : Type*} (φ : G → ℂ)
    (s : Finset ι) (t : Finset κ) (g : ι → G) (k : κ → G)
    (c : ι → ℂ) (d : κ → ℂ) :
    form φ (∑ i ∈ s, MonoidAlgebra.single (g i) (c i))
        (∑ j ∈ t, MonoidAlgebra.single (k j) (d j)) =
      ∑ i ∈ s, ∑ j ∈ t, star (c i) * d j * φ ((g i)⁻¹ * k j) := by
  simp only [form, map_sum, dagger_single, Finset.sum_mul, Finset.mul_sum,
    MonoidAlgebra.single_mul_single, omega_single]
  exact Finset.sum_comm

private theorem form_expand (φ : G → ℂ) (a b : MonoidAlgebra ℂ G) :
    form φ a b =
      ∑ i ∈ a.coeff.support, ∑ j ∈ b.coeff.support, star (a.coeff i) * b.coeff j * φ (i⁻¹ * j) := by
  simpa only [id_eq, sum_basis] using
    form_sum φ a.coeff.support b.coeff.support id id a.coeff b.coeff

private theorem form_conj {φ : G → ℂ} (h₁ : φ 1 = 1)
    (hp : PositiveDefinite φ) (a b : MonoidAlgebra ℂ G) :
    star (form φ a b) = form φ b a := by
  rw [form_expand, form_expand, star_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [star_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [star_mul, star_star, coeff_inv h₁ hp, mul_inv_rev, inv_inv]
  ring

private theorem form_nonneg {φ : G → ℂ} (hp : PositiveDefinite φ)
    (a : MonoidAlgebra ℂ G) : (form φ a a).im = 0 ∧ 0 ≤ (form φ a a).re := by
  classical
  let e := (Fintype.equivFin (↥a.coeff.support)).symm
  let g : Fin (Fintype.card (↥a.coeff.support)) → G := fun i => e i
  have h : (∑ i, ∑ j, star (a.coeff (g i)) * a.coeff (g j) * φ ((g i)⁻¹ * g j)) =
      form φ a a := by
    rw [form_expand]
    simp_rw [Finset.sum_subtype a.coeff.support (fun _ => Iff.rfl)]
    simp only [g, ← Equiv.sum_comp e]
  simpa only [h] using hp _ g (fun i => a.coeff (g i))

private theorem map_eq_omega {φ : G → ℂ} {f : MonoidAlgebra ℂ G →ₗ[ℂ] ℂ}
    (hf : ∀ g, f (MonoidAlgebra.single g 1) = φ g) : f = omega φ := by
  apply LinearMap.ext
  intro a
  refine MonoidAlgebra.induction_on (motive := fun x => f x = omega φ x) a ?_ ?_ ?_
  · intro g
    change f (MonoidAlgebra.single g 1) = omega φ (MonoidAlgebra.single g 1)
    rw [hf, omega_single, one_mul]
  · intro a b ha hb
    rw [map_add, map_add, ha, hb]
  · intro c a ha
    rw [map_smul, map_smul, ha]

private theorem rep_pos {φ : G → ℂ} (h : HasCyclicRepresentation φ) :
    PositiveDefinite φ := by
  obtain ⟨V, normed, hilbert, _, ρ, v, _, hmul, _, _, hφ⟩ := h
  letI := normed
  letI := hilbert
  intro n g c
  let w : V := ∑ i, c i • ρ (g i) v
  have hinner (i j : Fin n) : inner ℂ (ρ (g i) v) (ρ (g j) v) = φ ((g i)⁻¹ * g j) := by
    have he : ρ (g j) v = ρ (g i) (ρ ((g i)⁻¹ * g j) v) := by
      rw [← LinearIsometryEquiv.trans_apply, ← hmul, mul_inv_cancel_left]
    rw [he, LinearIsometryEquiv.inner_map_map, hφ]
  have hw : inner ℂ w w = ∑ i, ∑ j, star (c i) * c j * φ ((g i)⁻¹ * g j) := by
    simp only [w, sum_inner, inner_sum, inner_smul_left, inner_smul_right, hinner,
      starRingEnd_apply, mul_assoc, Finset.mul_sum, mul_left_comm]
    exact Finset.sum_comm
  change (∑ i, ∑ j, star (c i) * c j * φ ((g i)⁻¹ * g j)).im = 0 ∧
    0 ≤ (∑ i, ∑ j, star (c i) * c j * φ ((g i)⁻¹ * g j)).re
  rw [← hw]
  exact ⟨inner_self_im (𝕜 := ℂ) w, inner_self_nonneg (𝕜 := ℂ) (x := w)⟩

private def translate (g : G) : MonoidAlgebra ℂ G ≃ₗ[ℂ] MonoidAlgebra ℂ G where
  __ := LinearMap.mulLeft ℂ (MonoidAlgebra.of ℂ G g)
  invFun a := MonoidAlgebra.of ℂ G g⁻¹ * a
  left_inv a := by
    change MonoidAlgebra.of ℂ G g⁻¹ * (MonoidAlgebra.of ℂ G g * a) = a
    rw [← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]
  right_inv a := by
    change MonoidAlgebra.of ℂ G g * (MonoidAlgebra.of ℂ G g⁻¹ * a) = a
    rw [← mul_assoc, ← map_mul, mul_inv_cancel, map_one, one_mul]

private theorem translate_apply (g : G) (a : MonoidAlgebra ℂ G) :
    translate g a = MonoidAlgebra.of ℂ G g * a := rfl

private theorem dagger_translate (g : G) (a : MonoidAlgebra ℂ G) :
    dagger (translate g a) = dagger a * MonoidAlgebra.of ℂ G g⁻¹ := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb, add_mul]
  | single x c =>
    change dagger (MonoidAlgebra.single g 1 * MonoidAlgebra.single x c) =
      dagger (MonoidAlgebra.single x c) * MonoidAlgebra.single g⁻¹ 1
    simp only [MonoidAlgebra.single_mul_single, dagger_single, mul_inv_rev, one_mul, mul_one]

private theorem form_translate (φ : G → ℂ) (g : G) (a b : MonoidAlgebra ℂ G) :
    form φ (translate g a) (translate g b) = form φ a b := by
  simp only [form, dagger_translate]
  simp only [translate_apply]
  rw [mul_assoc, ← mul_assoc (MonoidAlgebra.of ℂ G g⁻¹), ← map_mul,
    inv_mul_cancel, map_one, one_mul]

private theorem form_one_single (φ : G → ℂ) (g : G) :
    form φ 1 (MonoidAlgebra.single g 1) = φ g := by
  simp only [form, MonoidAlgebra.one_def, dagger_single, MonoidAlgebra.single_mul_single,
    inv_one, star_one, one_mul, omega_single]

private def gnsCore {φ : G → ℂ} (h₁ : φ 1 = 1) (hp : PositiveDefinite φ) :
    PreInnerProductSpace.Core ℂ (MonoidAlgebra ℂ G) where
  inner := form φ
  conj_inner_symm a b := form_conj h₁ hp b a
  re_inner_nonneg a := (form_nonneg hp a).2
  add_left a b c := by simp only [form, map_add, add_mul]
  smul_left a b r := by
    simp only [form, map_smulₛₗ, smul_mul_assoc, smul_eq_mul, RingHom.id_apply]

private theorem pos_rep {φ : G → ℂ} (h₁ : φ 1 = 1) (hp : PositiveDefinite φ) :
    HasCyclicRepresentation φ := by
  letI core : PreInnerProductSpace.Core ℂ (MonoidAlgebra ℂ G) := gnsCore h₁ hp
  letI : SeminormedAddCommGroup (MonoidAlgebra ℂ G) :=
    InnerProductSpace.Core.toSeminormedAddCommGroup (𝕜 := ℂ)
  letI : InnerProductSpace ℂ (MonoidAlgebra ℂ G) := InnerProductSpace.ofCore core
  let V := Completion (MonoidAlgebra ℂ G)
  let j : MonoidAlgebra ℂ G →ₗ[ℂ] V := Completion.toComplₗᵢ.toLinearMap
  have hj : DenseRange j := Completion.denseRange_coe
  have hj_norm (g : G) (a : MonoidAlgebra ℂ G) : ‖j (translate g a)‖ = ‖j a‖ := by
    change ‖((translate g a : MonoidAlgebra ℂ G) : V)‖ = ‖(a : V)‖
    rw [Completion.norm_coe, Completion.norm_coe]
    change Real.sqrt (form φ (translate g a) (translate g a)).re = Real.sqrt (form φ a a).re
    rw [form_translate]
  let ρ (g : G) : V ≃ₗᵢ[ℂ] V :=
    (translate g).extendOfIsometry j j hj hj (hj_norm g)
  have hρ (g : G) (a : MonoidAlgebra ℂ G) : ρ g (j a) = j (translate g a) :=
    LinearEquiv.extendOfIsometry_eq (translate g) j j hj hj (hj_norm g) a
  have hj_inner (a b : MonoidAlgebra ℂ G) : inner ℂ (j a) (j b) = form φ a b :=
    Completion.inner_coe a b
  have horbit (g : G) : ρ g (j 1) = j (MonoidAlgebra.single g 1) := by
    rw [hρ, translate_apply, mul_one]
    rfl
  refine ⟨V, inferInstance, inferInstance, inferInstance, ρ, j 1, ?_, ?_, ?_, ?_, ?_⟩
  · apply LinearIsometryEquiv.ext
    intro z
    refine Completion.ext' (ρ 1).continuous continuous_id ?_ z
    intro a
    change ρ 1 (j a) = j a
    rw [hρ, translate_apply, map_one, one_mul]
  · intro g h
    apply LinearIsometryEquiv.ext
    intro z
    refine Completion.ext' (ρ (g * h)).continuous ((ρ h).trans (ρ g)).continuous ?_ z
    intro a
    change ρ (g * h) (j a) = ρ g (ρ h (j a))
    simp only [hρ, translate_apply, map_mul, mul_assoc]
  · change ‖((1 : MonoidAlgebra ℂ G) : V)‖ = 1
    rw [Completion.norm_coe]
    change Real.sqrt (form φ 1 1).re = 1
    have hform : form φ 1 1 = 1 := by
      simpa only [← MonoidAlgebra.one_def, h₁] using form_one_single φ (1 : G)
    simp [hform]
  · refine Dense.mono ?_ hj
    rintro _ ⟨a, rfl⟩
    induction a using MonoidAlgebra.induction_on with
    | of g => exact Submodule.subset_span ⟨g, horbit g⟩
    | add a b ha hb =>
      rw [map_add]
      exact Submodule.add_mem _ ha hb
    | smul c a ha =>
      rw [map_smul]
      exact Submodule.smul_mem _ c ha
  · intro g
    rw [horbit, hj_inner, form_one_single]

end

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_459222.main := by
  intro G inst φ h₁
  constructor
  · constructor
    · intro hp
      refine ⟨omega φ, ⟨?_, ?_, ?_⟩, fun f hf => map_eq_omega hf.2.2⟩
      · rw [MonoidAlgebra.one_def, omega_single, one_mul, h₁]
      · intro b
        dsimp only
        rw [sum_basis (MonoidAlgebra.ofCoeff b), ← dagger_apply (MonoidAlgebra.ofCoeff b)]
        exact form_nonneg hp (MonoidAlgebra.ofCoeff b)
      · intro g
        rw [omega_single, one_mul]
    · rintro ⟨f, ⟨_, hpos, hcoeff⟩, _⟩ n g c
      rw [map_eq_omega hcoeff] at hpos
      let a : MonoidAlgebra ℂ G := ∑ i, MonoidAlgebra.single (g i) (c i)
      have ha := hpos a.coeff
      dsimp only at ha
      rw [sum_basis, ← dagger_apply, ← form] at ha
      simpa only [a, form_sum] using ha
  · exact ⟨pos_rep h₁, rep_pos⟩
