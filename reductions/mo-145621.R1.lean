import OMAStatements.S_mo_145621
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic

/-!
Reduction of the affine quadric extension conjecture to sphere topology and
ramified holomorphic lifting. Credit: @UlteriorAI.

The topological step uses Hopf's degree theorem
(https://visuallibrary.net/ihd/periodical/titleinfo/154282).
The analytic step specializes Franc Forstnerič's Oka principle for liftings,
Theorem 1.3 of The Oka principle for multivalued sections of ramified mappings
(https://arxiv.org/abs/math/0107039).
-/

namespace OMA.R_mo_145621_R1

open OMA.S_mo_145621 Set Filter
open scoped Topology

private theorem quadratic_smul {n : ℕ} (a : ℂ) (z : Space n) :
    quadratic (a • z) = a ^ 2 * quadratic z := by
  unfold quadratic
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _ => by
    change (a * z i) ^ 2 = a ^ 2 * z i ^ 2
    ring)

private theorem differentiable_quadratic {n : ℕ} :
    Differentiable ℂ (@quadratic n) := by
  unfold quadratic
  fun_prop

private theorem continuous_of_holomorphic {n : ℕ} {g : Quadric n → Quadric n}
    (hg : HolomorphicOnQuadric g) : Continuous g := by
  rw [continuous_iff_continuousAt]
  intro x
  obtain ⟨U, hU, hx, G, hG, hEq⟩ := hg x
  rw [ContinuousAt, tendsto_subtype_rng]
  have hcomp := (hG.differentiableAt (hU.mem_nhds hx)).continuousAt.comp
    (continuous_subtype_val.continuousAt (x := x))
  refine hcomp.congr ?_
  filter_upwards [continuous_subtype_val.continuousAt.preimage_mem_nhds (hU.mem_nhds hx)] with y hy
  exact hEq y hy

private theorem continuous_lifting {n : ℕ} {g : Quadric n ≃ Quadric n}
    (hg : HolomorphicOnQuadric g)
    (L : Space n →L[ℂ] Space n) (hL : ∀ z, quadratic (L z) = quadratic z)
    (H : ℝ × Quadric n → Quadric n) (hH : Continuous H)
    (h0 : ∀ x, (H (0, x)).val = L x.val) (h1 : ∀ x, H (1, x) = g x) :
    ∃ F₀ : Space n → Space n, Continuous F₀ ∧ Extends F₀ g ∧
      (∀ z, quadratic (F₀ z) = quadratic z) ∧
      ∃ U : Set (Space n), IsOpen U ∧
        (∀ z, quadratic z = 0 ∨ quadratic z = 1 → z ∈ U) ∧
        DifferentiableOn ℂ F₀ U := by
  classical
  -- Rescale the fibers near q = 1 to the unit quadric. The cutoff is
  -- constant near both the unit fiber and the boundary of the tube.
  let d (z : Space n) : ℝ := ‖quadratic z - 1‖
  let s : Set (Space n) := {z | d z ≤ 1 / 2}
  let a (z : Space n) : ℂ := quadratic z ^ (1 / 2 : ℂ)
  let r (z : Space n) : Space n := (a z)⁻¹ • z
  let t (z : Space n) : ℝ := min 1 (2 - 4 * d z)
  have hd : Continuous d := (differentiable_quadratic.continuous.sub continuous_const).norm
  have hs : IsClosed s := isClosed_le hd continuous_const
  have ht : Continuous t := continuous_const.min (continuous_const.sub (continuous_const.mul hd))
  have ha_sq (z : Space n) : a z ^ 2 = quadratic z := by
    change (quadratic z ^ (1 / 2 : ℂ)) ^ (2 : ℕ) = quadratic z
    rw [← Complex.cpow_mul_nat]
    norm_num
  have hslit {z} (hz : z ∈ s) : quadratic z ∈ Complex.slitPlane := by
    have h : ‖quadratic z - 1‖ < 1 := lt_of_le_of_lt hz (by norm_num)
    simpa using Complex.mem_slitPlane_of_norm_lt_one h
  have haz {z} (hz : z ∈ s) : a z ≠ 0 := by
    intro h
    have hq : quadratic z = 0 := by rw [← ha_sq z, h, zero_pow (by decide : 2 ≠ 0)]
    exact Complex.zero_notMem_slitPlane (hq ▸ hslit hz)
  have had {z} (hz : z ∈ s) : DifferentiableAt ℂ a z :=
    (differentiable_quadratic z).cpow_const (hslit hz)
  have hrd {z} (hz : z ∈ s) : DifferentiableAt ℂ r z :=
    ((had hz).inv (haz hz)).smul differentiableAt_id
  have hrq {z} (hz : z ∈ s) : quadratic (r z) = 1 := by
    change quadratic ((a z)⁻¹ • z) = 1
    rw [quadratic_smul, inv_pow, ← ha_sq z, inv_mul_cancel₀ (pow_ne_zero _ (haz hz))]
  let R (z : s) : Quadric n := ⟨r z.val, hrq z.property⟩
  have hR : Continuous R := by
    apply Continuous.subtype_mk
    exact continuousOn_iff_continuous_domRestrict.mp (fun z hz => (hrd hz).continuousAt.continuousWithinAt)
  let B (z : s) : Space n := a z.val • (H (t z.val, R z)).val
  have hB : Continuous B := by
    have ha : Continuous (fun z : s => a z.val) :=
      continuousOn_iff_continuous_domRestrict.mp (fun z hz => (had hz).continuousAt.continuousWithinAt)
    exact ha.smul (continuous_subtype_val.comp
      (hH.comp ((ht.comp continuous_subtype_val).prodMk hR)))
  let F₀ (z : Space n) : Space n := if hz : z ∈ s then B ⟨z, hz⟩ else L z
  have hInside {z : Space n} (hz : z ∈ s) : F₀ z = B ⟨z, hz⟩ := dif_pos hz
  have hOutside {z : Space n} (hz : z ∉ s) : F₀ z = L z := dif_neg hz
  have hFar {z : Space n} (hz : 1 / 2 ≤ d z) : F₀ z = L z := by
    by_cases hz' : z ∈ s
    · have hd' : d z = 1 / 2 := le_antisymm hz' hz
      have ht' : t z = 0 := by norm_num [t, hd']
      rw [hInside hz']
      change a z • (H (t z, R ⟨z, hz'⟩)).val = L z
      rw [ht', h0]
      change a z • L ((a z)⁻¹ • z) = L z
      rw [map_smul, smul_smul, mul_inv_cancel₀ (haz hz'), one_smul]
    · exact hOutside hz'
  have hcont : Continuous F₀ := by
    let s' : Set (Space n) := {z | 1 / 2 ≤ d z}
    have hs' : IsClosed s' := isClosed_le continuous_const hd
    have inside : ContinuousOn F₀ s := continuousOn_iff_continuous_domRestrict.mpr
      (hB.congr fun z => (hInside z.property).symm)
    have outside : ContinuousOn F₀ s' := L.continuous.continuousOn.congr fun _ hz => hFar hz
    have cover : s ∪ s' = univ := by
      ext z
      exact iff_true_intro (le_total (d z) (1 / 2))
    simpa [cover] using inside.union_of_isClosed outside hs hs'
  have hFq (z : Space n) : quadratic (F₀ z) = quadratic z := by
    by_cases hz : z ∈ s
    · rw [hInside hz]
      change quadratic (a z • (H (t z, R ⟨z, hz⟩)).val) = quadratic z
      rw [quadratic_smul, (H _).property, mul_one, ha_sq]
    · rw [hOutside hz, hL]
  have ha_one {z : Space n} (hz : quadratic z = 1) : a z = 1 := by
    simp [a, hz, Complex.one_cpow]
  have ht_one {z : Space n} (hz : d z < 1 / 4) : t z = 1 := by
    change min 1 (2 - 4 * d z) = 1
    exact min_eq_left (by linarith)
  have hd_one {z : Space n} (hz : quadratic z = 1) : d z < 1 / 4 := by
    simp [d, hz]
  have hs_of_near {z : Space n} (hz : d z < 1 / 4) : z ∈ s :=
    le_of_lt (lt_trans hz (by norm_num))
  have hnear (z : Space n) (hz : d z < 1 / 4) :
      F₀ z = a z • (g (R ⟨z, hs_of_near hz⟩)).val := by
    have hz' := hs_of_near hz
    rw [hInside hz']
    change a z • (H (t z, R ⟨z, hz'⟩)).val = _
    rw [ht_one hz, h1]
  refine ⟨F₀, hcont, ?_, hFq, ?_⟩
  · intro x
    have hx := hd_one x.property
    have hRx : R ⟨x.val, hs_of_near hx⟩ = x := by
      apply Subtype.ext
      change (a x.val)⁻¹ • x.val = x.val
      simp [ha_one x.property]
    rw [hnear x.val hx, hRx, ha_one x.property, one_smul]
  · -- On the inner neighborhood the normalized map is g. On the outer
    -- neighborhood it is the linear map L.
    let S₁ : Set (Space n) := {z | d z < 1 / 4}
    let S₀ : Set (Space n) := {z | 1 / 2 < d z}
    have hS₁ : IsOpen S₁ := isOpen_lt hd continuous_const
    have hS₀ : IsOpen S₀ := isOpen_lt continuous_const hd
    refine ⟨S₁ ∪ S₀, hS₁.union hS₀, ?_, ?_⟩
    · rintro z (hz | hz)
      · right
        change (1 / 2 : ℝ) < d z
        norm_num [d, hz]
      · exact Or.inl (hd_one hz)
    · intro z hz
      apply DifferentiableAt.differentiableWithinAt
      rcases hz with hz | hz
      · let x := R ⟨z, hs_of_near hz⟩
        obtain ⟨V, hV, hx, G, hG, hGEq⟩ := hg x
        have hz' := hs_of_near hz
        have hrz : r z ∈ V := hx
        have hlocal : DifferentiableAt ℂ (fun w => a w • G (r w)) z :=
          (had hz').smul ((hG.differentiableAt (hV.mem_nhds hrz)).comp z (hrd hz'))
        apply hlocal.congr_of_eventuallyEq
        filter_upwards [hS₁.mem_nhds hz,
          (hrd hz').continuousAt.preimage_mem_nhds (hV.mem_nhds hrz)] with w hw hv
        have hw' := hs_of_near hw
        rw [hnear w hw, hGEq (R ⟨w, hw'⟩) hv]
      · apply (L.differentiable z).congr_of_eventuallyEq
        filter_upwards [hS₀.mem_nhds hz] with w hw
        exact hFar (le_of_lt hw)

/-- A self-homeomorphism of the unit quadric is homotopic to the restriction
of a complex-linear isometry of the quadratic form. The real unit sphere is
a deformation retract, and its self-maps are classified by degree. -/
def H1 : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ g : Quadric n ≃ Quadric n,
    Continuous g → Continuous g.symm →
    ∃ (L : Space n →L[ℂ] Space n) (H : ℝ × Quadric n → Quadric n),
      (∀ z, quadratic (L z) = quadratic z) ∧ Continuous H ∧
        (∀ x, (H (0, x)).val = L x.val) ∧ (∀ x, H (1, x) = g x)

/-- Ramified holomorphic lifting for the map q : ℂⁿ → ℂ, with
interpolation over the inverse image of the values 0 and 1. -/
def H2 : Prop :=
  ∀ (n m : ℕ), 0 < n → ∀ (p : Space m → ℂ), Differentiable ℂ p →
    ∀ (F₀ : Space m → Space n), Continuous F₀ →
      (∀ z, quadratic (F₀ z) = p z) →
      (∃ U : Set (Space m), IsOpen U ∧
        (∀ z, p z = 0 ∨ p z = 1 → z ∈ U) ∧ DifferentiableOn ℂ F₀ U) →
      ∃ F : Space m → Space n, Differentiable ℂ F ∧
        (∀ z, quadratic (F z) = p z) ∧
        (∀ z, p z = 0 ∨ p z = 1 → F z = F₀ z)

theorem main : H1 → H2 → type_of% @OMA.S_mo_145621.main := by
  intro topology oka n hn g hg
  obtain ⟨L, H, hL, hH, h0, h1⟩ :=
    topology n hn g (continuous_of_holomorphic hg.1) (continuous_of_holomorphic hg.2)
  obtain ⟨F₀, hc, he, hq, hlocal⟩ := continuous_lifting hg.1 L hL H hH h0 h1
  obtain ⟨F, holomorphic, preserves, agrees⟩ :=
    oka n n hn quadratic differentiable_quadratic F₀ hc hq hlocal
  exact ⟨F, holomorphic, fun x => (agrees x.val (Or.inr x.property)).trans (he x), preserves⟩

end OMA.R_mo_145621_R1
