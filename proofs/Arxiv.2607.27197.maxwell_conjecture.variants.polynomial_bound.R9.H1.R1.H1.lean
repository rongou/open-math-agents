import OMAReductions.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R9_H1_R1
import Mathlib

/- Combined proof assembled from the merged child components. Credits to the original authors. -/


/-! Split the prescribed-anchor transfer into generic force-direction
measurements on the old array and physical planting on a measured array. -/
namespace OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R9_H1_R1_H1_R1

open Arxiv.«2607.27197»

def H1 : Prop :=
  let E := EuclideanSpace ℝ (Fin 3)
  ∀ n : ℕ, 0 < n →
    let grid (j : Fin (n / 2)) : E := EuclideanSpace.single 0 ((j.val : ℝ) + 1)
    let field (v : Fin n → ℝ) (c : Fin n → E) (x : E) : E :=
      ∑ i, v i • ((‖x - c i‖ ^ 3)⁻¹ • (x - c i))
    let measured (v : Fin n → ℝ) (c : Fin n → E) (U : Finset E) :=
      (∀ j i, grid j ≠ c i) ∧ (∀ x ∈ U, ∀ j, x ≠ grid j) ∧
      (∀ j, field v c (grid j) ≠ 0) ∧
      ∀ w, (∀ j, ∃ t : ℝ, field w c (grid j) = t • field v c (grid j)) → ∃ t : ℝ, w = t • v
    ∀ (q : Fin n → ℝ) (a : Fin n → E),
    Function.Injective a → (∀ i, q i ≠ 0) → ∀ T : Finset E,
    (∀ x ∈ T, x ∈ nondegenerateEquilibria q a) →
    ∃ (v : Fin n → ℝ) (c : Fin n → E) (U : Finset E), Function.Injective c ∧
      (∀ i, v i ≠ 0) ∧ (∀ x ∈ U, x ∈ nondegenerateEquilibria v c) ∧
      T.card ≤ U.card ∧ measured v c U

def H2 : Prop :=
  let E := EuclideanSpace ℝ (Fin 3)
  ∀ n : ℕ, 0 < n →
    let grid (j : Fin (n / 2)) : E := EuclideanSpace.single 0 ((j.val : ℝ) + 1)
    let field (v : Fin n → ℝ) (c : Fin n → E) (x : E) : E :=
      ∑ i, v i • ((‖x - c i‖ ^ 3)⁻¹ • (x - c i))
    let measured (v : Fin n → ℝ) (c : Fin n → E) (U : Finset E) :=
      (∀ j i, grid j ≠ c i) ∧ (∀ x ∈ U, ∀ j, x ≠ grid j) ∧
      (∀ j, field v c (grid j) ≠ 0) ∧
      ∀ w, (∀ j, ∃ t : ℝ, field w c (grid j) = t • field v c (grid j)) → ∃ t : ℝ, w = t • v
    ∀ (q : Fin n → ℝ) (a : Fin n → E),
    Function.Injective a → (∀ i, q i ≠ 0) → ∀ T : Finset E,
    (∀ x ∈ T, x ∈ nondegenerateEquilibria q a) → measured q a T →
    let m := n / 2
    ∃ (p : Fin (n + m) → ℝ) (b : Fin (n + m) → E) (S : Finset E),
      Function.Injective b ∧ (∀ i, p i ≠ 0) ∧ (∀ j : Fin m, p (Fin.natAdd n j) = 1) ∧
      (∀ j, grid j ∈ nondegenerateEquilibria p b) ∧
      (∀ v : Fin (n + m) → ℝ, (∀ j, grid j ∈ equilibria v b) ↔ ∃ t : ℝ, v = t • p) ∧
      (∀ x ∈ S, x ∈ nondegenerateEquilibria p b) ∧ T.card + m ≤ S.card

theorem main : H1 → H2 → OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R9_H1_R1.H1 := by
  intro generic plant n hn q a ha hq T hT
  obtain ⟨v, c, U, hc, hv, hU, hTU, hmeas⟩ := generic n hn q a ha hq T hT
  obtain ⟨p, b, S, hb, hp, hunit, hanchor, hker, hS, hsize⟩ := plant n hn v c hc hv U hU hmeas
  exact ⟨p, b, S, hb, hp, hunit, hanchor, hker, hS, by omega⟩

end OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R9_H1_R1_H1_R1


namespace OMACombCase1


/-! Generic force direction measurements preserving a finite Morse equilibrium sample. -/

namespace OMA.MaxwellWeakProbe.Aux
open scoped RealInnerProductSpace
abbrev E := EuclideanSpace ℝ (Fin 3)

noncomputable def coulomb (v : E) : E := (‖v‖ ^ 3)⁻¹ • v
noncomputable def undo (w : E) : E := (Real.sqrt ‖w‖ ^ 3)⁻¹ • w

lemma norm_coulomb (v : E) : ‖coulomb v‖ = (‖v‖⁻¹)^2 := by
  by_cases h : v = 0
  · simp [h, coulomb]
  rw [coulomb, norm_smul, Real.norm_of_nonneg (by positivity)]
  field_simp [norm_ne_zero_iff.mpr h]

lemma undo_coulomb (v : E) : undo (coulomb v) = v := by
  by_cases h : v = 0
  · simp [h, coulomb, undo]
  rw [undo, norm_coulomb, Real.sqrt_sq (by positivity), coulomb, smul_smul]
  simp [norm_ne_zero_iff.mpr h]

lemma coulomb_undo (v : E) : coulomb (undo v) = v := by
  by_cases h : v = 0
  · simp [h, coulomb, undo]
  have hs := Real.sqrt_pos.mpr (norm_pos_iff.mpr h)
  have hn : ‖undo v‖ = (Real.sqrt ‖v‖)⁻¹ := by
    rw [undo, norm_smul, Real.norm_of_nonneg (by positivity)]
    field_simp
    nlinarith [Real.sq_sqrt (norm_nonneg v)]
  rw [coulomb, hn, undo, smul_smul]
  simp [hs.ne']

lemma coulomb_smooth {v : E} (h : v ≠ 0) : ContDiffAt ℝ 1 coulomb v := by
  have hn : ContDiffAt ℝ 1 (fun z : E => ‖z‖) v := contDiffAt_id.norm ℝ h
  exact ((hn.pow 3).inv (pow_ne_zero 3 (norm_ne_zero_iff.mpr h))).smul contDiffAt_id

lemma undo_smooth {v : E} (h : v ≠ 0) : ContDiffAt ℝ 1 undo v := by
  have hn : ContDiffAt ℝ 1 (fun z : E => ‖z‖) v := contDiffAt_id.norm ℝ h
  have hp := norm_pos_iff.mpr h
  exact (((hn.sqrt hp.ne').pow 3).inv (pow_ne_zero 3 (Real.sqrt_pos.mpr hp).ne')).smul contDiffAt_id


end OMA.MaxwellWeakProbe.Aux

namespace OMA.MaxwellWeakProbe.Scale
open OMA.MaxwellWeakProbe.Aux
lemma coulomb_positive_smul (r : ℝ) (hr : 0 < r) (x : E) :
    coulomb (r • x) = (r ^ 2)⁻¹ • coulomb x := by
  simp only [coulomb, norm_smul, Real.norm_eq_abs, abs_of_pos hr, mul_pow, mul_inv_rev, smul_smul]
  congr 1
  field_simp
end OMA.MaxwellWeakProbe.Scale

namespace OMA.MaxwellWeakProbe.Homogeneity
open OMA.MaxwellWeakProbe.Aux
/-- Differential of the Coulomb kernel respects its degree-minus-two homogeneity. -/
lemma coulomb_derivative_homogeneous (r : ℝ) (hr : 0 < r) (z v : E) (hz : z ≠ 0) :
    fderiv ℝ coulomb (r • z) (r • v) = (r ^ 2)⁻¹ • fderiv ℝ coulomb z v := by
  have hr0 : r ≠ 0 := ne_of_gt hr
  have hrz : r • z ≠ 0 := smul_ne_zero hr0 hz
  have h1 := (((coulomb_smooth hrz).differentiableAt one_ne_zero).hasFDerivAt).comp z
    ((hasFDerivAt_id z).const_smul r)
  have h2 := (((coulomb_smooth hz).differentiableAt one_ne_zero).hasFDerivAt).const_smul ((r ^ 2)⁻¹)
  have hf : (fun y : E => coulomb (r • y)) = fun y => (r ^ 2)⁻¹ • coulomb y :=
    funext (OMA.MaxwellWeakProbe.Scale.coulomb_positive_smul r hr)
  change HasFDerivAt (fun y : E => coulomb (r • y)) _ z at h1
  rw [hf] at h1
  have he := h1.unique h2
  have hv := congrArg (fun L : E →L[ℝ] E => L v) he
  simpa using hv


end OMA.MaxwellWeakProbe.Homogeneity

/-! The Coulomb probe kernel is locally invertible away from its pole and
its force and derivative have exact scaling under a weak probe. -/

namespace OMA.MaxwellWeakProbe
open OMA.MaxwellWeakProbe.Aux OMA.MaxwellWeakProbe.Homogeneity

/-- The derivative of the explicit inverse is a left inverse of the kernel derivative. -/
theorem kernel_derivative_left_inverse {v : E} (hv : v ≠ 0) :
    (fderiv ℝ undo (coulomb v)).comp (fderiv ℝ coulomb v) = 1 := by
  have hw : coulomb v ≠ 0 := by
    intro h
    have := undo_coulomb v
    exact hv (by simpa [h, undo] using this.symm)
  have hd := ((undo_smooth hw).differentiableAt one_ne_zero).hasFDerivAt.comp v
    ((coulomb_smooth hv).differentiableAt one_ne_zero).hasFDerivAt
  have he : undo ∘ coulomb = id := funext undo_coulomb
  rw [he] at hd
  apply ContinuousLinearMap.ext
  intro x
  exact congrArg (fun L : E →L[ℝ] E => L x) (hd.unique (hasFDerivAt_id v))

/-- The same derivative is a two-sided inverse. -/
theorem kernel_derivative_right_inverse {v : E} (hv : v ≠ 0) :
    (fderiv ℝ coulomb v).comp (fderiv ℝ undo (coulomb v)) = 1 := by
  have hw : coulomb v ≠ 0 := by
    intro h
    have := undo_coulomb v
    exact hv (by simpa [h, undo] using this.symm)
  have hc : HasFDerivAt coulomb (fderiv ℝ coulomb v) (undo (coulomb v)) := by
    simpa only [undo_coulomb] using ((coulomb_smooth hv).differentiableAt one_ne_zero).hasFDerivAt
  have hd := hc.comp (coulomb v) ((undo_smooth hw).differentiableAt one_ne_zero).hasFDerivAt
  have he : coulomb ∘ undo = id := funext coulomb_undo
  rw [he] at hd
  apply ContinuousLinearMap.ext
  intro x
  exact congrArg (fun L : E →L[ℝ] E => L x) (hd.unique (hasFDerivAt_id (coulomb v)))

/-- A probe of strength δ² at b, viewed at b+δv, has unscaled force K(v). -/
theorem probe_force (δ : ℝ) (hδ : 0 < δ) (b v : E) :
    (δ^2) • coulomb ((b + δ • v) - b) = coulomb v := by
  rw [add_sub_cancel_left, OMA.MaxwellWeakProbe.Scale.coulomb_positive_smul δ hδ, smul_smul]
  simp [pow_ne_zero 2 hδ.ne']

/-- The spatial derivative of that force is δ⁻¹ times DK(v). -/
theorem probe_derivative (δ : ℝ) (hδ : 0 < δ) (b v : E) (hv : v ≠ 0) :
    fderiv ℝ (fun x : E => (δ^2) • coulomb (x-b)) (b + δ • v) =
      δ⁻¹ • fderiv ℝ coulomb v := by
  have hd : δ • v ≠ 0 := smul_ne_zero hδ.ne' hv
  have hc : HasFDerivAt coulomb (fderiv ℝ coulomb (δ • v)) ((b + δ • v)-b) := by
    simpa using ((coulomb_smooth hd).differentiableAt one_ne_zero).hasFDerivAt
  have hf := (hc.comp (b + δ • v) ((hasFDerivAt_id (b + δ • v)).sub_const b)).const_smul (δ^2)
  change HasFDerivAt (fun x : E => (δ^2) • coulomb (x-b)) _ _ at hf
  rw [hf.fderiv]
  apply ContinuousLinearMap.ext
  intro w
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.sub_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.zero_apply, sub_zero]
  have hh := coulomb_derivative_homogeneous δ hδ v w hv
  rw [map_smul] at hh
  have he := congrArg (fun z : E => δ • z) hh
  simp only [smul_smul] at he
  have hcoeff : δ * (δ^2)⁻¹ = δ⁻¹ := by field_simp
  rw [hcoeff] at he
  simpa [pow_two] using he

end OMA.MaxwellWeakProbe

/-! Coordinate minors for prescribed force measurements on a grid. -/

namespace OMA.MaxwellProbeWitness
open OMA.MaxwellWeakProbe.Aux OMA.MaxwellWeakProbe Filter Set
open scoped Topology BigOperators

private noncomputable def axis (k : Fin 3) : E := EuclideanSpace.single k (1 : ℝ)

noncomputable def minor {J I : Type*} (b : J → E) (tag : I → J × Fin 3)
    (ε : ℝ) : Matrix I I ℝ :=
  fun i k => (ε ^ 2) * (coulomb (b (tag i).1 - (b (tag k).1 - ε • axis (tag k).2))) (tag i).2

theorem minor_tendsto_identity {J I : Type*} [DecidableEq I] (b : J → E)
    (hb : Function.Injective b) (tag : I → J × Fin 3) (ht : Function.Injective tag) :
    Tendsto (minor b tag) (𝓝[>] (0 : ℝ)) (𝓝 (1 : Matrix I I ℝ)) := by
  classical
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro k
  by_cases hsame : (tag i).1 = (tag k).1
  · have he : ∀ᶠ ε in 𝓝[>] (0 : ℝ), minor b tag ε i k = (1 : Matrix I I ℝ) i k := by
      filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with ε hε
      have hprobe := probe_force ε hε (b (tag k).1 - ε • axis (tag k).2) (axis (tag k).2)
      rw [sub_add_cancel] at hprobe
      have hker : coulomb (axis (tag k).2) = axis (tag k).2 := by
        simp [coulomb, axis, PiLp.norm_single]
      have hc := congrArg (fun v : E => v (tag i).2) (hprobe.trans hker)
      change minor b tag ε i k = _
      simpa only [minor, hsame, axis, PiLp.single_apply, PiLp.smul_apply,
        smul_eq_mul, Matrix.one_apply, show ((tag i).2 = (tag k).2 ↔ i = k) from
          ⟨fun hk => ht (Prod.ext hsame hk), fun hk => congrArg (fun t => (tag t).2) hk⟩] using hc
    exact tendsto_const_nhds.congr' (he.mono fun _ h => h.symm)
  · have hne : b (tag i).1 - b (tag k).1 ≠ 0 := sub_ne_zero.mpr (fun h => hsame (hb h))
    have hC : ContinuousAt (fun ε : ℝ => b (tag i).1 - (b (tag k).1 - ε • axis (tag k).2)) 0 := by
      fun_prop
    have hK : ContinuousAt
        (fun ε : ℝ => coulomb (b (tag i).1 - (b (tag k).1 - ε • axis (tag k).2))) 0 := by
      apply ContinuousAt.comp' _ hC
      simpa only [zero_smul, sub_zero] using (coulomb_smooth hne).continuousAt
    have hcoord : ContinuousAt (fun ε : ℝ =>
        (coulomb (b (tag i).1 - (b (tag k).1 - ε • axis (tag k).2))) (tag i).2) 0 :=
      ((PiLp.continuous_apply (p := 2) (β := fun _ : Fin 3 => ℝ) (tag i).2).continuousAt).comp hK
    have hMc : ContinuousAt (fun ε : ℝ => ε ^ 2 *
        (coulomb (b (tag i).1 - (b (tag k).1 - ε • axis (tag k).2))) (tag i).2) 0 := by
      exact (continuous_id.continuousAt.pow 2).mul hcoord
    have hM := hMc.tendsto.mono_left
      (show 𝓝[>] (0 : ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
    have hik : i ≠ k := fun he => hsame (congrArg (fun t => (tag t).1) he)
    simpa only [minor, id_eq, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_mul,
      Matrix.one_apply, if_neg hik] using hM

theorem exists_nonzero_minor {J I : Type*} [Fintype I] [DecidableEq I] (b : J → E)
    (hb : Function.Injective b) (tag : I → J × Fin 3) (ht : Function.Injective tag) :
    ∃ ε : ℝ, 0 < ε ∧ (minor b tag ε).det ≠ 0 := by
  have hd : Continuous (Matrix.det : Matrix I I ℝ → ℝ) := continuous_id.matrix_det
  have h := hd.continuousAt.tendsto.comp (minor_tendsto_identity b hb tag ht)
  have hdet : Tendsto (fun ε => (minor b tag ε).det) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    rw [Matrix.det_one] at h
    exact h
  have hne : ∀ᶠ ε in 𝓝[>] (0 : ℝ), (minor b tag ε).det ≠ 0 :=
    hdet (isOpen_compl_singleton.mem_nhds (one_ne_zero : (1 : ℝ) ≠ 0))
  have hpos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
  have he := hne.and hpos
  obtain ⟨ε, hne, hpos⟩ := he.exists
  exact ⟨ε, hpos, hne⟩


/-- Assign consecutive pairs of old nonreference columns to the two
transverse coordinates at consecutive anchors. -/
def gridTag (n : ℕ) (i : Fin n) : Fin ((n + 1) / 2) × Fin 3 :=
  (⟨i.val / 2, by have := i.isLt; omega⟩, if i.val % 2 = 0 then 1 else 2)

theorem gridTag_injective (n : ℕ) : Function.Injective (gridTag n) := by
  intro i k h
  have hdiv : i.val / 2 = k.val / 2 := congrArg (fun p => p.1.val) h
  have hmod : (if i.val % 2 = 0 then (1 : Fin 3) else 2) =
      (if k.val % 2 = 0 then (1 : Fin 3) else 2) := congrArg Prod.snd h
  apply Fin.ext
  by_cases hi : i.val % 2 = 0 <;> by_cases hk : k.val % 2 = 0 <;>
    simp [hi, hk] at hmod <;> omega

theorem gridTag_transverse (n : ℕ) (i : Fin n) : (gridTag n i).2 ≠ 0 := by
  change (if i.val % 2 = 0 then (1 : Fin 3) else 2) ≠ 0
  split <;> decide


/-- The fixed grid admits a witness with only one nonzero reference strength. -/
theorem exists_grid_direction_witness (n : ℕ) :
    let b : Fin ((n+1)/2) → E := fun j => EuclideanSpace.single 0 (j.val + 1 : ℝ)
    ∃ (q : Fin (n+1) → ℝ) (a : Fin (n+1) → E),
      q 0 = 1 ∧ (∀ i j, a i ≠ b j) ∧
      (∀ j, (∑ i, q i • coulomb (b j - a i)) ≠ 0) ∧
      ∀ (v : Fin (n+1) → ℝ) (t : Fin ((n+1)/2) → ℝ),
        (∀ j, (∑ i, v i • coulomb (b j - a i)) =
          t j • (∑ i, q i • coulomb (b j - a i))) →
        ∃ c : ℝ, ∀ i, v i = c * q i := by
  classical
  dsimp only
  let b : Fin ((n+1)/2) → E := fun j => EuclideanSpace.single 0 (j.val + 1 : ℝ)
  change ∃ (q : Fin (n+1) → ℝ) (a : Fin (n+1) → E),
      q 0 = 1 ∧ (∀ i j, a i ≠ b j) ∧
      (∀ j, (∑ i, q i • coulomb (b j - a i)) ≠ 0) ∧
      ∀ (v : Fin (n+1) → ℝ) (t : Fin ((n+1)/2) → ℝ),
        (∀ j, (∑ i, v i • coulomb (b j - a i)) =
          t j • (∑ i, q i • coulomb (b j - a i))) →
        ∃ c : ℝ, ∀ i, v i = c * q i
  have hb0 (j : Fin ((n+1)/2)) : b j 0 = j.val + 1 := by simp [b]
  have hbz (j : Fin ((n+1)/2)) (k : Fin 3) (hk : k ≠ 0) : b j k = 0 := by
    change (EuclideanSpace.single 0 (j.val + 1 : ℝ)) k = 0
    rw [PiLp.single_apply, if_neg hk]
  have hbne (j : Fin ((n+1)/2)) : b j ≠ 0 := by
    intro he
    have hc := congrArg (fun v : E => v (0 : Fin 3)) he
    rw [hb0] at hc
    change (j.val : ℝ) + 1 = 0 at hc
    have hn : (0 : ℝ) ≤ j.val := Nat.cast_nonneg _
    linarith
  have hb : Function.Injective b := by
    intro i j h
    have hc := congrArg (fun v : E => v (0 : Fin 3)) h
    rw [hb0, hb0] at hc
    apply Fin.ext
    exact Nat.cast_injective (R := ℝ) (add_right_cancel hc)
  obtain ⟨ε, hε, hdet⟩ := exists_nonzero_minor b hb (gridTag n) (gridTag_injective n)
  let q : Fin (n+1) → ℝ := Fin.cons 1 0
  let a : Fin (n+1) → E := Fin.cons 0 (fun i => b (gridTag n i).1 - ε • axis (gridTag n i).2)
  have href (j : Fin ((n+1)/2)) : (∑ i, q i • coulomb (b j - a i)) = coulomb (b j) := by
    rw [Fin.sum_univ_succ]
    simp [q,a]
  have hKz (j : Fin ((n+1)/2)) (k : Fin 3) (hk : k ≠ 0) : coulomb (b j) k = 0 := by
    simp [coulomb, PiLp.smul_apply, hbz j k hk]
  refine ⟨q, a, by simp [q], ?_, ?_, ?_⟩
  · intro i j
    refine Fin.cases (by simpa [a] using (hbne j).symm) (fun k => ?_) i
    intro he
    have hc := congrArg (fun x : E => x (gridTag n k).2) he
    change (b (gridTag n k).1 - ε • axis (gridTag n k).2) (gridTag n k).2 = _ at hc
    simp [PiLp.sub_apply, PiLp.smul_apply, axis, hbz _ _ (gridTag_transverse n k)] at hc
    linarith
  · intro j
    rw [href]
    intro h
    apply hbne j
    simp only [coulomb, smul_eq_zero] at h
    rcases h with hz | hz
    · exact False.elim ((inv_ne_zero (pow_ne_zero _ (norm_ne_zero_iff.mpr (hbne j)))) hz)
    · exact hz
  · intro v t ht
    have hk (i : Fin n) :
        ∑ l : Fin n, v l.succ * coulomb (b (gridTag n i).1 - a l.succ) (gridTag n i).2 = 0 := by
      let L : E →ₗ[ℝ] ℝ := PiLp.projₗ (p := 2) (β := fun _ : Fin 3 => ℝ) (gridTag n i).2
      have hi := congrArg L (ht (gridTag n i).1)
      rw [href, Fin.sum_univ_succ] at hi
      simp only [map_add, map_sum, map_smul, smul_eq_mul] at hi
      change v 0 * coulomb (b (gridTag n i).1 - a 0) (gridTag n i).2 +
        (∑ l : Fin n, v l.succ * coulomb (b (gridTag n i).1 - a l.succ) (gridTag n i).2) =
          t (gridTag n i).1 * coulomb (b (gridTag n i).1) (gridTag n i).2 at hi
      simpa [a, hKz _ _ (gridTag_transverse n i)] using hi
    have hmul : (minor b (gridTag n) ε).mulVec (fun l => v l.succ) = 0 := by
      funext i
      change (∑ l : Fin n, minor b (gridTag n) ε i l * v l.succ) = 0
      calc
        _ = ε ^ 2 * ∑ l : Fin n, v l.succ *
            coulomb (b (gridTag n i).1 - a l.succ) (gridTag n i).2 := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro l hl
          change (_ * _) * _ = _ * (_ * _)
          simp only [minor, a, Fin.cons_succ]
          ring
        _ = 0 := by rw [hk i, mul_zero]
    have hv : (fun l : Fin n => v l.succ) = 0 :=
      Matrix.eq_zero_of_mulVec_eq_zero hdet hmul
    refine ⟨v 0, fun i => Fin.cases (by simp [q]) (fun l => ?_) i⟩
    simpa [q] using congrFun hv l

end OMA.MaxwellProbeWitness

/-! A common quadratic bend connects two site arrays while avoiding finitely
many fixed anchors at every real parameter. -/

namespace OMA.MaxwellProbePath
open Set
abbrev E := EuclideanSpace ℝ (Fin 3)

/-- Each span of two vectors is proper in three-space. -/
lemma span_pair_ne_top (v w : E) : Submodule.span ℝ {v,w} ≠ ⊤ := by
  classical
  let S : Finset E := {v,w}
  have hs : Module.finrank ℝ (Submodule.span ℝ (S : Set E)) ≤ 2 := by
    calc
      _ ≤ S.card := finrank_span_finset_le_card S
      _ ≤ 2 := by
        calc
          S.card ≤ ({w} : Finset E).card + 1 := Finset.card_insert_le v _
          _ = 2 := by simp
  intro h
  have heq : Submodule.span ℝ (S : Set E) = ⊤ := by simpa [S] using h
  rw [heq, finrank_top] at hs
  have hd : Module.finrank ℝ E ≤ 2 := hs
  have hdim : Module.finrank ℝ E = 3 := by simp [E]
  omega

/-- A single bend vector simultaneously avoids every prescribed site-anchor
pair for all real parameter values, including outside the unit interval. -/
theorem exists_common_bend {n m : ℕ} (a c : Fin n → E) (b : Fin m → E)
    (ha : ∀ i j, a i ≠ b j) (hc : ∀ i j, c i ≠ b j) :
    ∃ z : E, ∀ (i : Fin n) (j : Fin m) (t : ℝ),
      a i + t • (c i - a i) + (t * (1-t)) • z ≠ b j := by
  classical
  let P : Fin n × Fin m → Submodule ℝ E := fun ij =>
    Submodule.span ℝ {b ij.2 - a ij.1, c ij.1 - a ij.1}
  obtain ⟨z,hz⟩ := Submodule.exists_forall_notMem_of_forall_ne_top P
    (fun ij => span_pair_ne_top _ _)
  refine ⟨z, ?_⟩
  intro i j t h
  by_cases ht : t = 0
  · subst t
    exact ha i j (by simpa using h)
  by_cases ht1 : t = 1
  · subst t
    apply hc i j
    simpa using h
  have hco : t * (1-t) ≠ 0 := mul_ne_zero ht (sub_ne_zero.mpr (Ne.symm ht1))
  have hv : (t * (1-t)) • z = (b j - a i) - t • (c i - a i) := by
    rw [← h]
    abel
  have hm : (t * (1-t)) • z ∈ P (i,j) := by
    rw [hv]
    apply Submodule.sub_mem
    · exact Submodule.subset_span (by simp)
    · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  exact hz (i,j) ((P (i,j)).smul_mem_iff hco |>.mp hm)

/-- Both site arrays are connected by an entire analytic path avoiding every anchor. -/
theorem exists_analytic_path {n m : ℕ} (a c : Fin n → E) (b : Fin m → E)
    (ha : ∀ i j, a i ≠ b j) (hc : ∀ i j, c i ≠ b j) :
    ∃ A : ℝ → Fin n → E, A 0 = a ∧ A 1 = c ∧
      (∀ t i j, A t i ≠ b j) ∧ AnalyticOnNhd ℝ A Set.univ := by
  obtain ⟨z, hz⟩ := exists_common_bend a c b ha hc
  let A : ℝ → Fin n → E := fun t i => a i + t • (c i - a i) + (t * (1-t)) • z
  refine ⟨A, ?_, ?_, ?_, ?_⟩
  · funext i
    simp [A]
  · funext i
    simp [A]
  · intro t i j
    exact hz i j t
  · intro t _
    apply AnalyticAt.pi
    intro i
    change AnalyticAt ℝ (fun u : ℝ => a i + u • (c i - a i) + (u * (1-u)) • z) t
    fun_prop

end OMA.MaxwellProbePath

/-! A matrix for three-component direction measurements and one reference
strength. The augmented matrix is injective precisely when directions
determine the strength line, provided every measured field is nonzero. -/
namespace OMA.MaxwellDirectionMatrix
open Filter Matrix
open scoped Topology ContDiff BigOperators

variable {I J : Type*} [Fintype I] [DecidableEq I]
abbrev Rows (J : Type*) := Unit ⊕ (J × Fin 3 × Fin 3)

def valAt (D : J → Fin 3 → I → ℝ) (v : I → ℝ) (j : J) (k : Fin 3) : ℝ :=
  ∑ i, D j k i * v i

def augmented (D : J → Fin 3 → I → ℝ) (q : I → ℝ) (r : I) : Matrix (Rows J) I ℝ
  | .inl _, i => if i = r then 1 else 0
  | .inr (j, k, l), i => valAt D q j k * D j l i - valAt D q j l * D j k i

@[simp] theorem ref_row (D : J → Fin 3 → I → ℝ) (q v : I → ℝ) (r : I) :
    (augmented D q r).mulVec v (.inl ()) = v r := by
  simp [Matrix.mulVec, dotProduct, augmented, ite_mul]

theorem direction_row (D : J → Fin 3 → I → ℝ) (q v : I → ℝ) (r : I) (j : J) (k l : Fin 3) :
    (augmented D q r).mulVec v (.inr (j,k,l)) =
      valAt D q j k * valAt D v j l - valAt D q j l * valAt D v j k := by
  simp [Matrix.mulVec, dotProduct, augmented, valAt, sub_mul, Finset.sum_sub_distrib,
    Finset.mul_sum, mul_assoc]

def Determines (D : J → Fin 3 → I → ℝ) (q : I → ℝ) : Prop :=
  ∀ v, (∀ j, ∃ t : ℝ, ∀ k, valAt D v j k = t * valAt D q j k) → ∃ t : ℝ, v = t • q

theorem injective_of_determines (D : J → Fin 3 → I → ℝ) (q : I → ℝ) (r : I)
    (hr : q r ≠ 0) (hf : ∀ j, ∃ k, valAt D q j k ≠ 0) (h : Determines D q) :
    Function.Injective (augmented D q r).mulVec := by
  intro u v huv
  let z := u - v
  have hz : (augmented D q r).mulVec z = 0 := by
    simpa [z, Matrix.mulVec_sub, huv]
  obtain ⟨t, ht⟩ := h z (by
    intro j
    obtain ⟨k,hk⟩ := hf j
    refine ⟨valAt D z j k / valAt D q j k, fun l => ?_⟩
    have he := congrFun hz (Sum.inr (j,k,l))
    rw [direction_row] at he
    change _ - _ = 0 at he
    field_simp
    linarith only [sub_eq_zero.mp he, mul_comm (valAt D q j k) (valAt D z j l),
      mul_comm (valAt D q j l) (valAt D z j k)])
  have hh := congrFun hz (Sum.inl ())
  rw [ref_row, ht] at hh
  change t * q r = 0 at hh
  have ht0 := (mul_eq_zero.mp hh).resolve_right hr
  exact sub_eq_zero.mp (show z = 0 by simpa [ht0] using ht)

theorem determines_of_injective (D : J → Fin 3 → I → ℝ) (q : I → ℝ) (r : I)
    (hr : q r ≠ 0) (h : Function.Injective (augmented D q r).mulVec) : Determines D q := by
  intro v hv
  let t := v r / q r
  refine ⟨t, h (funext fun j => ?_)⟩
  rcases j with (a | ⟨j,k,l⟩)
  · cases a
    simp [t, hr]
  · obtain ⟨s,hs⟩ := hv j
    have hval (i : Fin 3) : valAt D (t • q) j i = t * valAt D q j i := by
      simp only [valAt, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      ring
    simp only [direction_row, hs, hval]
    ring

end OMA.MaxwellDirectionMatrix

/-! Moving charge sites along pole-free affine paths preserves analyticity.
A nonzero determinant at one parameter guarantees full rank arbitrarily near
every other parameter on the path. -/
open Set Filter
open scoped ContDiff Topology
namespace OMA.MaxwellProbeAnalytic

theorem analytic_kernel_path {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {z : ℝ → E} {t : ℝ} (hz : ContDiffAt ℝ ω z t) (h : z t ≠ 0) :
    AnalyticAt ℝ (fun s => (‖z s‖ ^ 3)⁻¹ • z s) t :=
  ((((hz.norm ℝ h).pow 3).inv (pow_ne_zero _ (norm_ne_zero_iff.mpr h))).smul hz).analyticAt

theorem determinant_nonzero_near {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ℝ → Matrix ι ι ℝ} (hA : ∀ i j t, ContDiffAt ℝ ω (fun s => A s i j) t)
    {w : ℝ} (hw : (A w).det ≠ 0) (t : ℝ) :
    ∀ᶠ s in 𝓝[≠] t, (A s).det ≠ 0 := by
  classical
  have ha : AnalyticOnNhd ℝ (fun s => (A s).det) univ := by
    intro s _
    apply ContDiffAt.analyticAt
    simp only [Matrix.det_apply']
    fun_prop (disch := aesop)
  by_contra h
  have hz := ha.eqOn_zero_of_preconnected_of_frequently_eq_zero
    isPreconnected_univ (mem_univ t) (by simpa using h)
  exact hw (hz (mem_univ w))

/-- A square minor of the direction constraints stays nonzero near any initial
parameter once it is nonzero at a witness. The rows choose two scalar force
components and the columns select original sites. -/
theorem direction_minor_nonzero_near {ι κ E : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (z : ι → κ → ℝ → E) (q : κ → ℝ → ℝ) (u v : ι → E →L[ℝ] ℝ) (col : ι → κ)
    (hz : ∀ i j t, ContDiffAt ℝ ω (z i j) t) (havoid : ∀ i j t, z i j t ≠ 0)
    (hq : ∀ j t, ContDiffAt ℝ ω (q j) t) :
    let k (i : ι) (j : κ) (s : ℝ) := (‖z i j s‖ ^ 3)⁻¹ • z i j s
    let A (s : ℝ) : Matrix ι ι ℝ := fun i l =>
      u i (k i (col l) s) * (∑ j, q j s * v i (k i j s)) -
      v i (k i (col l) s) * (∑ j, q j s * u i (k i j s))
    ∀ w, (A w).det ≠ 0 → ∀ t, ∀ᶠ s in 𝓝[≠] t, (A s).det ≠ 0 := by
  intro k A w hw t
  apply determinant_nonzero_near (A := A) _ hw t
  have hk (i j t) : ContDiffAt ℝ ω (k i j) t :=
    (analytic_kernel_path (hz i j t) (havoid i j t)).contDiffAt
  intro i j t
  dsimp only [A]
  fun_prop (disch := aesop)

end OMA.MaxwellProbeAnalytic

/-! A rectangular matrix of analytic direction measurements only needs one
full-rank witness. Its Gram determinant detects rank without choosing a minor. -/
namespace OMA.MaxwellProbeGram
open Filter Matrix
open scoped Topology ContDiff

theorem gram_iff {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]
    (B : Matrix J I ℝ) : (B.transpose * B).det ≠ 0 ↔ Function.Injective B.mulVec := by
  have hlin (A : Matrix J I ℝ) : Function.Injective A.mulVec ↔ A.mulVecLin.ker = ⊥ :=
    by simpa only [Matrix.coe_mulVecLin] using (LinearMap.ker_eq_bot (f := A.mulVecLin)).symm
  calc
    _ ↔ IsUnit (B.transpose * B).det := isUnit_iff_ne_zero.symm
    _ ↔ IsUnit (B.transpose * B) := (Matrix.isUnit_iff_isUnit_det _).symm
    _ ↔ Function.Injective (B.transpose * B).mulVec := Matrix.mulVec_injective_iff_isUnit.symm
    _ ↔ (B.transpose * B).mulVecLin.ker = ⊥ := by
      simpa only [Matrix.coe_mulVecLin] using
        (LinearMap.ker_eq_bot (f := (B.transpose * B).mulVecLin)).symm
    _ ↔ _ := by rw [B.ker_mulVecLin_transpose_mul_self, hlin]

theorem analytic_measurements {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]
    (B : ℝ → Matrix J I ℝ) (ha : ∀ j i t, ContDiffAt ℝ ω (fun s => B s j i) t)
    {w : ℝ} (hw : Function.Injective (B w).mulVec) (t : ℝ) :
    ∀ᶠ s in 𝓝[≠] t, Function.Injective (B s).mulVec := by
  let A (s : ℝ) := (B s).transpose * B s
  have hA (i j : I) (t : ℝ) : ContDiffAt ℝ ω (fun s => A s i j) t := by
    simp only [A, Matrix.mul_apply, Matrix.transpose_apply]
    fun_prop (disch := aesop)
  exact (OMA.MaxwellProbeAnalytic.determinant_nonzero_near hA ((gram_iff _).mpr hw) t).mono
    fun s hs => (gram_iff (B s)).mp hs

end OMA.MaxwellProbeGram

namespace OMA.MaxwellDirectionMatrix
open Filter Matrix
open scoped Topology ContDiff

private theorem scalar_near (f : ℝ → ℝ) (ha : ∀ t, ContDiffAt ℝ ω f t)
    {w : ℝ} (hw : f w ≠ 0) (t : ℝ) : ∀ᶠ s in 𝓝[≠] t, f s ≠ 0 := by
  have h : AnalyticOnNhd ℝ f Set.univ := fun s _ => (ha s).analyticAt
  by_contra hn
  have hall := h.eqOn_zero_of_preconnected_of_frequently_eq_zero
    isPreconnected_univ (Set.mem_univ t) (by simpa using hn)
  exact hw (hall (Set.mem_univ w))

theorem generic_directions {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]
    (D : ℝ → J → Fin 3 → I → ℝ) (q : ℝ → I → ℝ) (r : I)
    (hD : ∀ j k i t, ContDiffAt ℝ ω (fun s => D s j k i) t)
    (hq : ∀ i t, ContDiffAt ℝ ω (fun s => q s i) t)
    {w : ℝ} (hr : q w r ≠ 0) (hf : ∀ j, ∃ k, valAt (D w) (q w) j k ≠ 0)
    (hdet : Determines (D w) (q w)) (t : ℝ) :
    ∀ᶠ s in 𝓝[≠] t, Determines (D s) (q s) ∧ ∀ j, ∃ k, valAt (D s) (q s) j k ≠ 0 := by
  have hval (j k t) : ContDiffAt ℝ ω (fun s => valAt (D s) (q s) j k) t := by
    unfold valAt
    fun_prop (disch := aesop)
  have haug (j : Rows J) (i t) : ContDiffAt ℝ ω (fun s => augmented (D s) (q s) r j i) t := by
    rcases j with (_ | ⟨j,k,l⟩)
    · exact contDiffAt_const
    · exact ((hval j k t).mul (hD j l i t)).sub ((hval j l t).mul (hD j k i t))
  have hI := OMA.MaxwellProbeGram.analytic_measurements (fun s => augmented (D s) (q s) r)
    haug (injective_of_determines (D w) (q w) r hr hf hdet) t
  have hF : ∀ᶠ s in 𝓝[≠] t, ∀ j, ∃ k, valAt (D s) (q s) j k ≠ 0 := by
    apply eventually_all.mpr
    intro j
    obtain ⟨k,hk⟩ := hf j
    exact (scalar_near _ (hval j k) hk t).mono fun _ h => ⟨k,h⟩
  filter_upwards [hI, hF, scalar_near _ (hq r) hr t] with s hi hnon href
  exact ⟨determines_of_injective (D s) (q s) r href hi, hnon⟩

end OMA.MaxwellDirectionMatrix

/-! Analytic deformation to generic fixed-grid direction measurements. -/
namespace OMA.MaxwellGenericGrid
open OMA.MaxwellWeakProbe.Aux OMA.MaxwellDirectionMatrix Filter Set
open scoped Topology BigOperators ContDiff

noncomputable def field {n m : ℕ} (a : Fin n → E) (q : Fin n → ℝ)
    (b : Fin m → E) (j : Fin m) : E :=
  ∑ i, q i • coulomb (b j - a i)

noncomputable def coords {n m : ℕ} (a : Fin n → E) (b : Fin m → E)
    (j : Fin m) (k : Fin 3) (i : Fin n) : ℝ := coulomb (b j - a i) k

lemma field_coordinate {n m : ℕ} (a : Fin n → E) (q : Fin n → ℝ)
    (b : Fin m → E) (j : Fin m) (k : Fin 3) :
    field a q b j k = valAt (coords a b) q j k := by
  simp [field, valAt, coords, Finset.sum_apply, smul_eq_mul, mul_comm]

/-- A pole-free entire analytic path makes the fixed-grid forces nonzero and
strength directions rigid arbitrarily close to its starting configuration. -/
theorem generic_grid (n : ℕ) (q0 : Fin (n+1) → ℝ) (a0 : Fin (n+1) → E)
    (havoid : ∀ i (j : Fin ((n+1)/2)),
      a0 i ≠ EuclideanSpace.single 0 (j.val + 1 : ℝ)) :
    let b : Fin ((n+1)/2) → E := fun j => EuclideanSpace.single 0 (j.val + 1 : ℝ)
    ∃ (Q : ℝ → Fin (n+1) → ℝ) (A : ℝ → Fin (n+1) → E),
      Q 0 = q0 ∧ A 0 = a0 ∧ AnalyticOnNhd ℝ Q Set.univ ∧
      AnalyticOnNhd ℝ A Set.univ ∧ (∀ t i j, A t i ≠ b j) ∧
      ∀ᶠ t in 𝓝[≠] (0 : ℝ),
        (∀ j, field (A t) (Q t) b j ≠ 0) ∧
        ∀ v : Fin (n+1) → ℝ, (∀ j, ∃ s : ℝ,
          field (A t) v b j = s • field (A t) (Q t) b j) →
          ∃ s : ℝ, v = s • Q t := by
  classical
  dsimp only
  let b : Fin ((n+1)/2) → E := fun j => EuclideanSpace.single 0 (j.val + 1 : ℝ)
  obtain ⟨qw,aw,hqw,haw,hf,hw⟩ := OMA.MaxwellProbeWitness.exists_grid_direction_witness n
  obtain ⟨A,hA0,hA1,hAp,hAanalytic⟩ :=
    OMA.MaxwellProbePath.exists_analytic_path a0 aw b havoid haw
  let Q : ℝ → Fin (n+1) → ℝ := fun t i => q0 i + t * (qw i - q0 i)
  have hQ0 : Q 0 = q0 := by ext i; simp [Q]
  have hQ1 : Q 1 = qw := by ext i; simp [Q]
  have hQa : AnalyticOnNhd ℝ Q Set.univ := by
    intro t _
    apply AnalyticAt.pi
    intro i
    change AnalyticAt ℝ (fun s : ℝ => q0 i + s * (qw i-q0 i)) t
    fun_prop
  let D : ℝ → Fin ((n+1)/2) → Fin 3 → Fin (n+1) → ℝ := fun t => coords (A t) b
  have hD (j k i t) : ContDiffAt ℝ ω (fun s => D s j k i) t := by
    have ha : ContDiffAt ℝ ω (fun s => A s i) t :=
      (contDiffAt_pi.mp ((hAanalytic t (mem_univ t)).contDiffAt)) i
    have hz : ContDiffAt ℝ ω (fun s => b j - A s i) t := contDiffAt_const.sub ha
    have hn : b j - A t i ≠ 0 := sub_ne_zero.mpr (Ne.symm (hAp t i j))
    have hk : ContDiffAt ℝ ω (fun s : ℝ => (‖b j - A s i‖ ^ 3)⁻¹ • (b j - A s i)) t :=
      (OMA.MaxwellProbeAnalytic.analytic_kernel_path hz hn).contDiffAt
    have hh := (EuclideanSpace.proj k : E →L[ℝ] ℝ).contDiff.contDiffAt.comp t hk
    simpa [D, coords, coulomb, Function.comp_def] using hh
  have hQ (i t) : ContDiffAt ℝ ω (fun s => Q s i) t := by
    exact (contDiffAt_pi.mp ((hQa t (mem_univ t)).contDiffAt)) i
  have hD1 : D 1 = coords aw b := by simp [D,hA1]
  have hf' : ∀ j, ∃ k, valAt (D 1) (Q 1) j k ≠ 0 := by
    intro j
    by_contra! he
    apply hf j
    ext k
    change field aw qw b j k = 0
    rw [field_coordinate]
    simpa [hD1, hQ1] using he k
  have hw' : Determines (D 1) (Q 1) := by
    intro v hv
    choose c hc using hv
    have he : ∀ j, field aw v b j = c j • field aw qw b j := by
      intro j
      ext k
      simp only [field_coordinate, PiLp.smul_apply, smul_eq_mul]
      simpa [hD1, hQ1] using hc j k
    obtain ⟨s,hs⟩ := hw v c he
    refine ⟨s, ?_⟩
    ext i
    simpa [hQ1, Pi.smul_apply, smul_eq_mul] using hs i
  have hg := generic_directions D Q 0 hD hQ (w := 1) (by simp [hQ1, hqw]) hf' hw' 0
  refine ⟨Q,A,hQ0,hA0,hQa,hAanalytic,hAp,?_⟩
  filter_upwards [hg] with t ht
  refine ⟨?_, ?_⟩
  · intro j hz
    obtain ⟨k,hk⟩ := ht.2 j
    apply hk
    rw [← field_coordinate]
    exact congrArg (fun x : E => x k) hz
  · intro v hv
    apply ht.1 v
    intro j
    obtain ⟨s,hs⟩ := hv j
    refine ⟨s, fun k => ?_⟩
    rw [← field_coordinate, ← field_coordinate]
    exact congrArg (fun x : E => x k) hs

end OMA.MaxwellGenericGrid

/-! Simultaneous implicit branches for probe equations with a block-diagonal
linearization. -/

open Filter
open scoped Topology

namespace OMA.MaxwellProbeImplicit

variable {U V : Type*}
  [NormedAddCommGroup U] [NormedSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

omit [CompleteSpace U] [CompleteSpace V] in
private theorem spatial_derivative {G : U × V → V} {p : U × V}
    (h : DifferentiableAt ℝ G p) :
    fderiv ℝ (fun u => G (p.1, u)) p.2 =
      (fderiv ℝ G p).comp (ContinuousLinearMap.inr ℝ U V) := by
  rcases p with ⟨t, u⟩
  exact (h.hasFDerivAt.comp u (hasFDerivAt_prodMk_right (𝕜 := ℝ) t u)).fderiv

/-- An implicit branch keeps the field zero and the spatial derivative invertible. -/
theorem implicit_branch (G : U × V → V) (t₀ : U) (u₀ : V)
    (hs : ContDiffAt ℝ 1 G (t₀, u₀)) (hz : G (t₀, u₀) = 0)
    (hinv : (fderiv ℝ (fun u => G (t₀, u)) u₀).IsInvertible) :
    ∃ u : U → V, u t₀ = u₀ ∧ ContDiffAt ℝ 1 u t₀ ∧
      ∀ᶠ t in 𝓝 t₀, G (t, u t) = 0 ∧
        (fderiv ℝ (fun v => G (t, v)) (u t)).IsInvertible := by
  let p : U × V := (t₀, u₀)
  change ContDiffAt ℝ 1 G p at hs
  change (fderiv ℝ (fun u => G (p.1, u)) p.2).IsInvertible at hinv
  rw [spatial_derivative (hs.differentiableAt one_ne_zero)] at hinv
  let u := hs.implicitFunction one_ne_zero hinv
  have hu : ContDiffAt ℝ 1 u t₀ := hs.contDiffAt_implicitFunction one_ne_zero hinv
  have hu₀ : u t₀ = u₀ := hs.implicitFunction_apply_self one_ne_zero hinv
  refine ⟨u, hu₀, hu, ?_⟩
  have hcont : ContinuousAt (fun z : U × V =>
      (fderiv ℝ G z).comp (ContinuousLinearMap.inr ℝ U V)) p := by
    have hdf := (hs.fderiv_right (m := 0) (by simp)).continuousAt
    fun_prop
  have hopen : IsOpen {L : V →L[ℝ] V | L.IsInvertible} := ContinuousLinearEquiv.isOpen
  have hinvNear := hcont.tendsto (hopen.mem_nhds hinv)
  have hdiff : ∀ᶠ z in 𝓝 p, DifferentiableAt ℝ G z :=
    (hs.eventually (by norm_num)).mono fun z h => h.differentiableAt one_ne_zero
  have ht : Tendsto (fun t => (t, u t)) (𝓝 t₀) (𝓝 p) :=
    tendsto_id.prodMk_nhds (hu.continuousAt.tendsto.trans (by rw [hu₀]))
  filter_upwards [hs.eventually_apply_implicitFunction one_ne_zero hinv, ht hinvNear, ht hdiff]
    with t hEq hInv hDiff
  exact ⟨hEq.trans hz, spatial_derivative hDiff ▸ hInv⟩

/-- If each equation's spatial derivative acts only on its corresponding
probe variable, invertibility of the individual blocks suffices. -/
theorem simultaneous_probes {ι : Type*} [Fintype ι]
    (G : U × (ι → V) → (ι → V)) (t₀ : U) (u₀ : ι → V)
    (A : ι → V ≃L[ℝ] V)
    (hs : ContDiffAt ℝ 1 G (t₀, u₀)) (hz : ∀ i, G (t₀, u₀) i = 0)
    (hblocks : ∀ i, HasFDerivAt (fun u => G (t₀, u) i)
      ((A i : V →L[ℝ] V).comp (ContinuousLinearMap.proj i)) u₀) :
    ∃ u : U → (ι → V), u t₀ = u₀ ∧ ContDiffAt ℝ 1 u t₀ ∧
      ∀ᶠ t in 𝓝 t₀, (∀ i, G (t, u t) i = 0) ∧
        (fderiv ℝ (fun v => G (t, v)) (u t)).IsInvertible := by
  let L := ContinuousLinearEquiv.piCongrRight A
  have hL : HasFDerivAt (fun u => G (t₀, u)) (L : (ι → V) →L[ℝ] (ι → V)) u₀ := by
    apply hasFDerivAt_pi''
    intro i
    exact hblocks i
  have hInv : (fderiv ℝ (fun u => G (t₀, u)) u₀).IsInvertible := ⟨L, hL.fderiv.symm⟩
  obtain ⟨u, hu₀, hu, heq⟩ := implicit_branch G t₀ u₀ hs (funext hz) hInv
  refine ⟨u, hu₀, hu, heq.mono ?_⟩
  intro t ht
  exact ⟨fun i => congrFun ht.1 i, ht.2⟩

/-- Finitely many simple zeros continue under the same parameter. Their
continuations stay distinct and avoid any finite set of continuously moving
sites that they originally avoided. -/
theorem persistent_sample {ι κ : Type*} [Fintype ι] [Fintype κ]
    (G : U × V → V) (t₀ : U) (x₀ : ι → V) (a : U → κ → V)
    (hinit : Function.Injective x₀) (hsite : ∀ j, ContinuousAt (fun t => a t j) t₀)
    (haway : ∀ i j, x₀ i ≠ a t₀ j)
    (hs : ∀ i, ContDiffAt ℝ 1 G (t₀, x₀ i)) (hz : ∀ i, G (t₀, x₀ i) = 0)
    (hinv : ∀ i, (fderiv ℝ (fun v => G (t₀, v)) (x₀ i)).IsInvertible) :
    ∃ x : ι → U → V, (∀ i, x i t₀ = x₀ i ∧ ContDiffAt ℝ 1 (x i) t₀) ∧
      ∀ᶠ t in 𝓝 t₀, Function.Injective (fun i => x i t) ∧
        (∀ i j, x i t ≠ a t j) ∧
        ∀ i, G (t, x i t) = 0 ∧ (fderiv ℝ (fun v => G (t, v)) (x i t)).IsInvertible := by
  choose x hbase hsmooth heq using fun i => implicit_branch G t₀ (x₀ i) (hs i) (hz i) (hinv i)
  have hcont (i : ι) : Tendsto (x i) (𝓝 t₀) (𝓝 (x₀ i)) := by
    rw [← hbase i]
    exact (hsmooth i).continuousAt
  have hInjective : ∀ᶠ t in 𝓝 t₀, Function.Injective (fun i => x i t) := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro j
    by_cases hij : i = j
    · exact Eventually.of_forall (fun _ _ => hij)
    · have hne : (x₀ i, x₀ j) ∈ (Set.diagonal V)ᶜ :=
        fun he => hij (hinit he)
      filter_upwards [(hcont i).prodMk_nhds (hcont j)
        (isClosed_diagonal.isOpen_compl.mem_nhds hne)] with t ht
      exact fun eq => False.elim (ht eq)
  have hAway : ∀ᶠ t in 𝓝 t₀, ∀ i j, x i t ≠ a t j := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro j
    have hn : (x₀ i, a t₀ j) ∈ (Set.diagonal V)ᶜ := haway i j
    exact (hcont i).prodMk_nhds (hsite j).tendsto
      (isClosed_diagonal.isOpen_compl.mem_nhds hn)
  refine ⟨x, fun i => ⟨hbase i, hsmooth i⟩, ?_⟩
  exact hInjective.and (hAway.and (eventually_all.mpr heq))

end OMA.MaxwellProbeImplicit

/-! Persistence of an original Morse sample after adding weak moving probes. -/

namespace OMA.MaxwellPlantSample

open OMA.MaxwellWeakProbe.Aux OMA.MaxwellProbeImplicit
open Arxiv.«2607.27197» Filter InnerProductSpace
open scoped Topology BigOperators Gradient RealInnerProductSpace

private abbrev Dual := E →L[ℝ] ℝ

private lemma grad_zero {V : E → ℝ} {x} :
    ∇ V x = 0 ↔ fderiv ℝ V x = 0 := by
  rw [← toDual_gradient]
  exact (toDual ℝ _).map_eq_zero_iff.symm

private lemma hessian_iff (V : E → ℝ) (x : E) :
    HasNondegenerateHessianAt V x ↔ (fderiv ℝ (fderiv ℝ V) x).IsInvertible := by
  let L := fderiv ℝ (fderiv ℝ V) x
  change (∀ v : E, v ≠ 0 → ∃ w, iteratedFDeriv ℝ 2 V x ![v,w] ≠ 0) ↔ L.IsInvertible
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  change (∀ v : E, v ≠ 0 → ∃ w, L v w ≠ 0) ↔ L.IsInvertible
  constructor
  · intro h
    have hk : L.ker = ⊥ := by
      apply LinearMap.ker_eq_bot'.mpr
      intro v hv
      by_contra hn
      obtain ⟨w, hw⟩ := h v hn
      change L v = 0 at hv
      exact hw (by rw [hv]; rfl)
    have hdim : Module.finrank ℝ E = Module.finrank ℝ Dual :=
      (toDual ℝ E).toLinearEquiv.finrank_eq
    have hr : L.range = ⊤ := LinearMap.range_eq_top.mpr
      ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp (LinearMap.ker_eq_bot.mp hk))
    exact ⟨ContinuousLinearEquiv.ofBijective L hk hr, rfl⟩
  · rintro ⟨A,hA⟩ v hv
    by_contra! h
    apply hv
    apply A.injective
    rw [map_zero]
    change (A : E →L[ℝ] Dual) v = 0
    rw [hA]
    ext w
    exact h w
private lemma dist_derivative (a x : E) (h : x ≠ a) :
    HasFDerivAt (fun y => dist y a) ((dist x a)⁻¹ • innerSL ℝ (x-a)) x := by
  have hn := norm_ne_zero_iff.mpr (sub_ne_zero.mpr h)
  have hs : HasFDerivAt (fun y : E => ‖y-a‖^2) (2 • innerSL ℝ (x-a)) x := by
    simpa using ((hasFDerivAt_id x).sub_const a).norm_sq
  convert! hs.sqrt (pow_ne_zero 2 hn) using 1
  · funext y
    simp [dist_eq_norm, Real.sqrt_sq (norm_nonneg _)]
  · simp only [dist_eq_norm, Real.sqrt_sq (norm_nonneg _), ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    congr 1
    field_simp
    norm_num

private noncomputable def dCharge (q : ℝ) (a x : E) : E →L[ℝ] ℝ :=
  (-q / dist x a ^ 3) • innerSL ℝ (x-a)

private lemma charge_derivative (q : ℝ) (a x : E) (h : x ≠ a) :
    HasFDerivAt (fun y => q / dist y a) (dCharge q a x) x := by
  have hn : dist x a ≠ 0 := dist_ne_zero.mpr h
  have hd := dist_derivative a x h
  convert! ((hasDerivAt_inv hn).comp_hasFDerivAt x hd).const_mul q using 1
  dsimp [dCharge]
  rw [smul_smul, smul_smul]
  congr 1
  field_simp
private lemma potential_derivative {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E) (x : E)
    (hx : ∀ j, x ≠ a j) :
    fderiv ℝ (potential q a) x = ∑ j, dCharge (q j) (a j) x := by
  exact (HasFDerivAt.fun_sum (u := Finset.univ)
    (fun j _ => charge_derivative (q j) (a j) x (hx j))).fderiv

private noncomputable def force {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E) (x : E) :=
  ∑ j, q j • coulomb (x - a j)

private lemma force_smooth {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E) {x : E}
    (hx : ∀ j, x ≠ a j) : ContDiffAt ℝ 1 (force q a) x := by
  unfold force
  apply ContDiffAt.sum
  intro j _
  have hs : ContDiffAt ℝ 1 (fun y : E => y - a j) x := contDiffAt_id.sub contDiffAt_const
  have hk := (coulomb_smooth (sub_ne_zero.mpr (hx j))).comp x hs
  exact (contDiffAt_const (c := q j)).smul hk

private lemma deriv_force {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E) {x : E}
    (hx : ∀ j, x ≠ a j) :
    fderiv ℝ (potential q a) x = (innerSL ℝ) (-force q a x) := by
  rw [potential_derivative _ _ _ hx, force, map_neg, map_sum, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  simp [dCharge, coulomb, map_smul, smul_smul, dist_eq_norm, div_eq_mul_inv]

private lemma mem_eq {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E) (x : E) :
    x ∈ equilibria q a ↔ (∀ j, x ≠ a j) ∧ force q a x = 0 := by
  change (x ∉ Set.range a ∧ _) ↔ _
  have haway : x ∉ Set.range a ↔ ∀ j, x ≠ a j := by simp [eq_comm]
  rw [haway]
  apply and_congr_right
  intro hx
  rw [grad_zero, deriv_force q a hx]
  change (toDual ℝ E) (-force q a x) = 0 ↔ _
  simp

private lemma hessian_iff_inj {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E) {x : E}
    (hx : ∀ j, x ≠ a j) :
    HasNondegenerateHessianAt (potential q a) x ↔ Function.Injective (fderiv ℝ (force q a) x) := by
  have hh : fderiv ℝ (potential q a) =ᶠ[𝓝 x] fun y => innerSL ℝ (-force q a y) := by
    filter_upwards [eventually_all.mpr (fun j => isOpen_compl_singleton.mem_nhds (hx j))] with y hy
    exact deriv_force q a hy
  have hd := (innerSL ℝ (E := E)).hasFDerivAt.comp x
    ((force_smooth q a hx).differentiableAt one_ne_zero).hasFDerivAt.neg
  rw [hessian_iff, hh.fderiv_eq]
  change (fderiv ℝ (innerSL ℝ (E := E) ∘ (-force q a)) x).IsInvertible ↔ _
  rw [hd.fderiv]
  let L := fderiv ℝ (force q a) x
  constructor
  · rintro ⟨A, hA⟩ v w h
    apply A.injective
    change (A : E →L[ℝ] (E →L[ℝ] ℝ)) v = (A : E →L[ℝ] (E →L[ℝ] ℝ)) w
    rw [hA]
    simp only [ContinuousLinearMap.comp_apply, neg_apply, h]
  · intro h
    have hsur := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := L.toLinearMap) rfl).mp h
    let B := ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.mpr h)
      (LinearMap.range_eq_top.mpr hsur)
    refine ⟨(B.trans (ContinuousLinearEquiv.neg ℝ)).trans (toDual ℝ E).toContinuousLinearEquiv, ?_⟩
    rfl

/-- The catalog equilibrium equation is the pole-free outward force equation. -/
theorem mem_equilibria_iff_force {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E) (x : E) :
    x ∈ equilibria q a ↔ (∀ j, x ≠ a j) ∧ (∑ j, q j • coulomb (x - a j)) = 0 :=
  mem_eq q a x

private lemma force_scale {n : ℕ} (r : ℝ) (q : Fin n → ℝ) (a : Fin n → E) (x : E) :
    force (fun j => r * q j) a x = r • force q a x := by
  simp only [force, Finset.smul_sum, mul_smul]

private lemma equilibria_scale {n : ℕ} (r : ℝ) (hr : r ≠ 0) (q : Fin n → ℝ) (a : Fin n → E) :
    equilibria (fun j => r * q j) a = equilibria q a := by
  ext x
  rw [mem_eq, mem_eq, force_scale]
  simp [hr]

private lemma hessian_scale_iff {n : ℕ} (r : ℝ) (hr : r ≠ 0) (q : Fin n → ℝ)
    (a : Fin n → E) {x : E} (hx : ∀ j, x ≠ a j) :
    HasNondegenerateHessianAt (potential (fun j => r * q j) a) x ↔
      HasNondegenerateHessianAt (potential q a) x := by
  rw [hessian_iff_inj _ _ hx, hessian_iff_inj _ _ hx]
  have hfun : force (fun j => r * q j) a = r • force q a :=
    funext (force_scale r q a)
  rw [hfun, (((force_smooth q a hx).differentiableAt one_ne_zero).hasFDerivAt.const_smul r).fderiv]
  constructor
  · intro h y z he
    apply h
    change r • (fderiv ℝ (force q a) x) y = r • (fderiv ℝ (force q a) x) z
    rw [he]
  · intro h y z he
    apply h
    change r • (fderiv ℝ (force q a) x) y = r • (fderiv ℝ (force q a) x) z at he
    exact (smul_right_injective E hr) he

/-- Multiplying all charge strengths by the same nonzero scalar preserves
the catalog Morse equilibrium set. -/
theorem nondegenerate_scale {n : ℕ} (r : ℝ) (hr : r ≠ 0)
    (q : Fin n → ℝ) (a : Fin n → E) :
    nondegenerateEquilibria (fun j => r * q j) a = nondegenerateEquilibria q a := by
  ext x
  change (_ ∧ _) ↔ (_ ∧ _)
  rw [equilibria_scale r hr]
  exact and_congr_right fun hx => hessian_scale_iff r hr q a ((mem_eq q a x).mp hx).1

/-- A zero of the outward Coulomb field with invertible derivative,
away from all charge sites, is a catalog Morse equilibrium. -/
theorem mem_nondegenerate_of_force {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E) (x : E)
    (haway : ∀ j, x ≠ a j)
    (hz : (∑ j, q j • coulomb (x - a j)) = 0)
    (hinv : (fderiv ℝ (fun y => ∑ j, q j • coulomb (y - a j)) x).IsInvertible) :
    x ∈ nondegenerateEquilibria q a := by
  refine ⟨(mem_eq q a x).mpr ⟨haway, hz⟩, (hessian_iff_inj q a haway).mpr ?_⟩
  obtain ⟨L, hL⟩ := hinv
  change Function.Injective (fderiv ℝ (fun y => ∑ j, q j • coulomb (y - a j)) x)
  rw [← hL]
  exact L.injective

/-- A finite sample avoiding the original sites and fixed probe anchors
continues to distinct physical Morse equilibria under weak probes. -/
theorem persistent_physical_sample {ι : Type*} [Fintype ι] {n m : ℕ}
    (q : Fin n → ℝ) (a : Fin n → E) (b : Fin m → E) (v : ℝ → Fin m → E)
    (hv : ContDiffAt ℝ 1 v 0) (x₀ : ι → E) (hi : Function.Injective x₀)
    (hx : ∀ i, x₀ i ∈ nondegenerateEquilibria q a)
    (hb : ∀ i j, x₀ i ≠ b j) :
    let Q := fun δ : ℝ => Fin.addCases q (fun _ : Fin m => δ ^ 2)
    let A := fun δ : ℝ => Fin.addCases a (fun j : Fin m => b j + δ • v δ j)
    ∃ x : ι → ℝ → E, (∀ i, x i 0 = x₀ i ∧ ContDiffAt ℝ 1 (x i) 0) ∧
      ∀ᶠ δ in 𝓝 (0 : ℝ), Function.Injective (fun i => x i δ) ∧
        (∀ i j, x i δ ≠ b j) ∧
        ∀ i, x i δ ∈ nondegenerateEquilibria (Q δ) (A δ) := by
  classical
  intro Q A
  let G : ℝ × E → E := fun z => ∑ j, Q z.1 j • coulomb (z.2 - A z.1 j)
  have hQ (j : Fin (n + m)) : ContDiffAt ℝ 1 (fun δ => Q δ j) 0 := by
    refine Fin.addCases ?_ ?_ j
    · intro i
      simpa [Q] using (contDiffAt_const : ContDiffAt ℝ 1 (fun _ : ℝ => q i) 0)
    · intro i
      simpa [Q] using (contDiffAt_id.pow 2 :
        ContDiffAt ℝ 1 (fun δ : ℝ => δ ^ 2) 0)
  have hA (j : Fin (n + m)) : ContDiffAt ℝ 1 (fun δ => A δ j) 0 := by
    refine Fin.addCases ?_ ?_ j
    · intro i
      simpa [A] using (contDiffAt_const : ContDiffAt ℝ 1 (fun _ : ℝ => a i) 0)
    · intro i
      have hvi : ContDiffAt ℝ 1 (fun δ => v δ i) 0 := (contDiffAt_pi.mp hv) i
      simpa [A] using (contDiffAt_const (c := b i)).add (contDiffAt_id.smul hvi)
  have hbase (i : ι) := (mem_eq q a (x₀ i)).mp (hx i).1
  have haway (i : ι) (j : Fin (n + m)) : x₀ i ≠ A 0 j := by
    refine Fin.addCases ?_ ?_ j
    · intro k
      simpa [A] using (hbase i).1 k
    · intro k
      simpa [A] using hb i k
  have hG (i : ι) : ContDiffAt ℝ 1 G (0, x₀ i) := by
    unfold G
    apply ContDiffAt.sum
    intro j _
    have haComp : ContDiffAt ℝ 1 (fun z : ℝ × E => A z.1 j) (0, x₀ i) :=
      ContDiffAt.comp (g := fun δ : ℝ => A δ j) (f := Prod.fst)
        (0, x₀ i) (hA j) contDiffAt_fst
    have hqComp : ContDiffAt ℝ 1 (fun z : ℝ × E => Q z.1 j) (0, x₀ i) :=
      ContDiffAt.comp (g := fun δ : ℝ => Q δ j) (f := Prod.fst)
        (0, x₀ i) (hQ j) contDiffAt_fst
    have hsub : ContDiffAt ℝ 1 (fun z : ℝ × E => z.2 - A z.1 j) (0, x₀ i) :=
      contDiffAt_snd.sub haComp
    have hk : ContDiffAt ℝ 1 (fun z : ℝ × E => coulomb (z.2 - A z.1 j)) (0, x₀ i) :=
      ContDiffAt.comp (g := coulomb) (f := fun z : ℝ × E => z.2 - A z.1 j)
        (0, x₀ i) (coulomb_smooth (sub_ne_zero.mpr (haway i j))) hsub
    exact hqComp.smul hk
  have hphysical (δ : ℝ) : (fun y => G (δ, y)) =
      force (Q δ) (A δ) := rfl
  have hzero : (fun y => G (0, y)) = force q a := by
    funext y
    change (∑ j, Q 0 j • coulomb (y - A 0 j)) = force q a y
    rw [Fin.sum_univ_add]
    simp [Q, A, force]
  have hinv (i : ι) : (fderiv ℝ (fun y => G (0, y)) (x₀ i)).IsInvertible := by
    rw [hzero]
    let L := fderiv ℝ (force q a) (x₀ i)
    have hj : Function.Injective L :=
      (hessian_iff_inj q a (hbase i).1).mp (hx i).2
    have hsurj := (LinearMap.injective_iff_surjective (f := L.toLinearMap)).mp hj
    exact ⟨ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.mpr hj)
      (LinearMap.range_eq_top.mpr hsurj), rfl⟩
  have hz (i : ι) : G (0, x₀ i) = 0 :=
    (congrFun hzero (x₀ i)).trans (hbase i).2
  obtain ⟨x, hinit, hnear⟩ := persistent_sample G 0 x₀ A hi
    (fun j => (hA j).continuousAt) haway hG hz hinv
  have hanchors : ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ i j, x i δ ≠ b j := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro j
    have ht : Tendsto (x i) (𝓝 (0 : ℝ)) (𝓝 (x₀ i)) := by
      rw [← (hinit i).1]
      exact (hinit i).2.continuousAt
    exact ht (isOpen_compl_singleton.mem_nhds (hb i j))
  refine ⟨x, hinit, (hnear.and hanchors).mono ?_⟩
  rintro δ ⟨⟨hinj, hsafe, hfield⟩, hfixed⟩
  refine ⟨hinj, hfixed, fun i => mem_nondegenerate_of_force (Q δ) (A δ) (x i δ)
    (hsafe i) ?_ ?_⟩
  · exact (congrFun (hphysical δ).symm (x i δ)).trans (hfield i).1
  · rw [← show (fun y => G (δ, y)) =
        (fun y => ∑ j, Q δ j • coulomb (y - A δ j)) from hphysical δ]
    exact (hfield i).2

/-- Distinct planted anchors add their full cardinality to a continued
finite sample that initially avoids them. -/
theorem persistent_sample_with_anchors {n m : ℕ}
    (q : Fin n → ℝ) (a : Fin n → E) (b : Fin m → E) (v : ℝ → Fin m → E)
    (hv : ContDiffAt ℝ 1 v 0) (T : Finset E)
    (hT : ∀ x ∈ T, x ∈ nondegenerateEquilibria q a)
    (hbi : Function.Injective b) (hb : ∀ x ∈ T, ∀ j, x ≠ b j) :
    let Q := fun δ : ℝ => Fin.addCases q (fun _ : Fin m => δ ^ 2)
    let A := fun δ : ℝ => Fin.addCases a (fun j : Fin m => b j + δ • v δ j)
    (∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ j, b j ∈ nondegenerateEquilibria (Q δ) (A δ)) →
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∃ S : Finset E, T.card + m = S.card ∧
      (∀ y ∈ S, y ∈ nondegenerateEquilibria (Q δ) (A δ)) ∧ ∀ j, b j ∈ S := by
  classical
  intro Q A hplanted
  obtain ⟨x, _, hnear⟩ := persistent_physical_sample q a b v hv
    (fun i : T => (i : E)) Subtype.val_injective
    (fun i => hT i i.property) (fun i => hb i i.property)
  filter_upwards [hnear.filter_mono nhdsWithin_le_nhds, hplanted] with δ hx hp
  rcases hx with ⟨hi, hd, hm⟩
  let f : T ⊕ Fin m → E := Sum.elim (fun i => x i δ) b
  have hf : Function.Injective f := by
    rintro (i | j) (i' | j') hh
    · exact congrArg Sum.inl (hi hh)
    · exact (hd i j' hh).elim
    · exact (hd i' j hh.symm).elim
    · exact congrArg Sum.inr (hbi hh)
  let e : T ⊕ Fin m ↪ E := ⟨f, hf⟩
  refine ⟨Finset.univ.map e, ?_, ?_, ?_⟩
  · simp
  · intro y hy
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hy
    rcases i with i | j
    · exact hm i
    · exact hp j
  · intro j
    exact Finset.mem_map.mpr ⟨Sum.inr j, Finset.mem_univ _, rfl⟩

/-- A finite Morse sample persists along a continuously differentiable
curve of strengths and sites. -/
theorem persistent_along_curve {n : ℕ} (q : ℝ → Fin n → ℝ) (a : ℝ → Fin n → E)
    (hq : ContDiffAt ℝ 1 q 0) (ha : ContDiffAt ℝ 1 a 0) (T : Finset E)
    (hT : ∀ x ∈ T, x ∈ nondegenerateEquilibria (q 0) (a 0)) :
    ∀ᶠ t in 𝓝 (0 : ℝ), ∃ S : Finset E, S.card = T.card ∧
      ∀ x ∈ S, x ∈ nondegenerateEquilibria (q t) (a t) := by
  classical
  let G : ℝ × E → E := fun z => force (q z.1) (a z.1) z.2
  have hb (i : T) := (mem_eq (q 0) (a 0) i).mp (hT i i.property).1
  have hs (i : T) : ContDiffAt ℝ 1 G (0, (i : E)) := by
    unfold G force
    apply ContDiffAt.sum
    intro j _
    let z₀ : ℝ × E := (0, i)
    have hqj : ContDiffAt ℝ 1 (fun z : ℝ × E => q z.1 j) z₀ :=
      ContDiffAt.comp (g := fun t => q t j) (f := Prod.fst) z₀
        ((contDiffAt_pi.mp hq) j) contDiffAt_fst
    have haj : ContDiffAt ℝ 1 (fun z : ℝ × E => a z.1 j) z₀ :=
      ContDiffAt.comp (g := fun t => a t j) (f := Prod.fst) z₀
        ((contDiffAt_pi.mp ha) j) contDiffAt_fst
    have hk : ContDiffAt ℝ 1 (fun z : ℝ × E => coulomb (z.2 - a z.1 j)) z₀ :=
      ContDiffAt.comp (g := coulomb) (f := fun z : ℝ × E => z.2 - a z.1 j)
        z₀ (coulomb_smooth (sub_ne_zero.mpr ((hb i).1 j))) (contDiffAt_snd.sub haj)
    exact hqj.smul hk
  have hi (i : T) : (fderiv ℝ (fun x => G (0, x)) (i : E)).IsInvertible := by
    let L := fderiv ℝ (force (q 0) (a 0)) (i : E)
    have hj : Function.Injective L :=
      (hessian_iff_inj (q 0) (a 0) (hb i).1).mp (hT i i.property).2
    exact ⟨ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.mpr hj)
      (LinearMap.range_eq_top.mpr ((LinearMap.injective_iff_surjective
        (f := L.toLinearMap)).mp hj)), rfl⟩
  obtain ⟨x, _, hnear⟩ := persistent_sample G 0 (fun i : T => (i : E)) a
    Subtype.val_injective (fun j => ((contDiffAt_pi.mp ha) j).continuousAt)
    (fun i => (hb i).1) hs (fun i => (hb i).2) hi
  filter_upwards [hnear] with t ht
  rcases ht with ⟨hinj, hsafe, hdata⟩
  let e : T ↪ E := ⟨fun i => x i t, hinj⟩
  refine ⟨Finset.univ.map e, by simp, ?_⟩
  intro y hy
  obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hy
  exact mem_nondegenerate_of_force (q t) (a t) (x i t) (hsafe i)
    (hdata i).1 (hdata i).2

/-- An analytic curve with an accumulating set of good parameters supplies nearby
good configurations carrying the entire Morse sample. -/
theorem frequent_sample_along_analytic_curve {n : ℕ}
    (q : ℝ → Fin n → ℝ) (a : ℝ → Fin n → E)
    (hq : AnalyticAt ℝ q 0) (ha : AnalyticAt ℝ a 0) (T : Finset E)
    (hT : ∀ x ∈ T, x ∈ nondegenerateEquilibria (q 0) (a 0))
    (good : ℝ → Prop) (hgood : ∃ᶠ t in 𝓝[≠] (0 : ℝ), good t) :
    ∃ᶠ t in 𝓝[≠] (0 : ℝ), good t ∧ ∃ S : Finset E, S.card = T.card ∧
      ∀ x ∈ S, x ∈ nondegenerateEquilibria (q t) (a t) := by
  have hnear := persistent_along_curve q a hq.contDiffAt ha.contDiffAt T hT
  exact hgood.and_eventually (hnear.filter_mono nhdsWithin_le_nhds)

private theorem mem_translate {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E) (x c : E)
    (hx : x ∈ nondegenerateEquilibria q a) :
    x + c ∈ nondegenerateEquilibria q (fun j => a j + c) := by
  obtain ⟨haway, hz⟩ := (mem_eq q a x).mp hx.1
  have hac (j : Fin n) : x + c ≠ a j + c := fun he => haway j (add_right_cancel he)
  have hforce : force q (fun j => a j + c) = fun y => force q a (y - c) := by
    funext y
    apply Finset.sum_congr rfl
    intro j _
    rw [sub_sub, add_comm c (a j)]
  have hdiff := ((force_smooth q a haway).differentiableAt one_ne_zero).hasFDerivAt
  have hdiff' : HasFDerivAt (force q a) (fderiv ℝ (force q a) x) ((x + c) - c) := by
    simpa only [add_sub_cancel_right] using hdiff
  have hd := hdiff'.comp (x + c) ((hasFDerivAt_id (x + c)).sub_const c)
  have hd' : HasFDerivAt (force q (fun j => a j + c))
      (fderiv ℝ (force q a) x) (x + c) := by
    rw [hforce]
    simpa only [Function.comp_def, ContinuousLinearMap.comp_id, add_sub_cancel_right, id_eq] using hd
  refine ⟨(mem_eq q (fun j => a j + c) (x + c)).mpr ⟨hac, ?_⟩, ?_⟩
  · simpa only [hforce, add_sub_cancel_right] using hz
  · apply (hessian_iff_inj q (fun j => a j + c) hac).mpr
    rw [hd'.fderiv]
    exact (hessian_iff_inj q a haway).mp hx.2

/-- Translating all sites and a test point by the same vector preserves
membership in the catalog Morse equilibrium set. -/
theorem nondegenerate_translate_iff {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E) (x c : E) :
    x + c ∈ nondegenerateEquilibria q (fun j => a j + c) ↔
      x ∈ nondegenerateEquilibria q a := by
  constructor
  · intro hx
    simpa using mem_translate q (fun j => a j + c) (x + c) (-c) hx
  · exact mem_translate q a x c

/-- A translation can move any finite set away from a fixed finite grid. -/
theorem exists_translation_avoiding (T B : Finset E) :
    ∃ c : E, ∀ x ∈ T, ∀ b ∈ B, x + c ≠ b := by
  classical
  let bad := (T ×ˢ B).image (fun z : E × E => z.2 - z.1)
  obtain ⟨c, hc⟩ := bad.finite_toSet.exists_notMem
  refine ⟨c, fun x hx b hb he => hc ?_⟩
  apply Finset.mem_image.mpr
  exact ⟨(x, b), Finset.mem_product.mpr ⟨hx, hb⟩, by
    change b - x = c
    rw [← he, add_comm x c, add_sub_cancel_right]⟩

end OMA.MaxwellPlantSample

/-! Persistence of samples under generic grid measurements. -/

namespace OMA.MaxwellGenericFinish

open OMA.MaxwellWeakProbe.Aux OMA.MaxwellPlantSample Filter Arxiv.«2607.27197»
open scoped Topology BigOperators

/-- Persist a Morse sample while the grid measurements become rigid. -/
theorem transfer {n m : ℕ} (b : Fin m → E) (q : Fin n → ℝ) (a : Fin n → E)
    (ha : Function.Injective a) (hq : ∀ i, q i ≠ 0)
    (T : Finset E) (hT : ∀ x ∈ T, x ∈ nondegenerateEquilibria q a)
    (P : (Fin n → ℝ) → (Fin n → E) → Prop)
    (generic : ∀ c : Fin n → E, (∀ i j, c i ≠ b j) →
      ∃ (Q : ℝ → Fin n → ℝ) (A : ℝ → Fin n → E),
        Q 0 = q ∧ A 0 = c ∧ AnalyticAt ℝ Q 0 ∧ AnalyticAt ℝ A 0 ∧
        ∀ᶠ t in 𝓝[≠] (0 : ℝ), P (Q t) (A t) ∧
          (∀ j i, b j ≠ A t i) ∧ ∀ j, (∑ i, Q t i • coulomb (b j - A t i)) ≠ 0) :
    ∃ (v : Fin n → ℝ) (c : Fin n → E) (U : Finset E), Function.Injective c ∧ (∀ i, v i ≠ 0) ∧
      (∀ x ∈ U, x ∈ nondegenerateEquilibria v c) ∧ T.card ≤ U.card ∧
      (∀ j i, b j ≠ c i) ∧ (∀ x ∈ U, ∀ j, x ≠ b j) ∧
      (∀ j, (∑ i, v i • coulomb (b j - c i)) ≠ 0) ∧ P v c := by
  classical
  obtain ⟨z,hz⟩ := exists_translation_avoiding (Finset.univ.image a) (Finset.univ.image b)
  let c : Fin n → E := fun i => a i + z
  have hc : Function.Injective c := fun i j h => ha (add_right_cancel h)
  obtain ⟨Q,A,hQ,hA,hQan,hAan,hgood⟩ := generic c
    (fun i j => hz _ (Finset.mem_image_of_mem a (Finset.mem_univ i)) _
      (Finset.mem_image_of_mem b (Finset.mem_univ j)))
  let shift : E ↪ E := ⟨(· + z), fun _ _ h => add_right_cancel h⟩
  let V := T.map shift
  have hV : ∀ x ∈ V, x ∈ nondegenerateEquilibria (Q 0) (A 0) := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
    rw [hQ,hA]
    exact (nondegenerate_translate_iff q a y z).2 (hT y hy)
  have hI : ∀ᶠ t in 𝓝 (0 : ℝ), Function.Injective (A t) := by
    have hpair : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i j : Fin n, i ≠ j → A t i ≠ A t j := by
      apply eventually_all.mpr
      intro i
      apply eventually_all.mpr
      intro j
      by_cases hij : i = j
      · exact Eventually.of_forall (fun _ h => (h hij).elim)
      have hne : A 0 i ≠ A 0 j := by rw [hA]; exact hc.ne hij
      have hcont : ContinuousAt (fun t => A t i - A t j) 0 :=
        ((continuous_apply i).continuousAt.comp hAan.continuousAt).sub
          ((continuous_apply j).continuousAt.comp hAan.continuousAt)
      exact (hcont.eventually_ne (sub_ne_zero.mpr hne)).mono fun t ht _ => sub_ne_zero.mp ht
    exact hpair.mono fun _ h _ _ he => by by_contra hn; exact h _ _ hn he
  have hW : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i, Q t i ≠ 0 := by
    apply eventually_all.mpr
    intro i
    exact ((continuous_apply i).continuousAt.comp hQan.continuousAt).eventually_ne
      (by change Q 0 i ≠ 0; rw [hQ]; exact hq i)
  have hS := persistent_along_curve Q A hQan.contDiffAt hAan.contDiffAt V hV
  obtain ⟨t,⟨hp,hs,hn⟩,hi,hw,U,hu,hU⟩ := (hgood.and
    ((hI.and (hW.and hS)).filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨Q t,A t,U,hi,hw,hU,by simp [hu,V],hs,?_,hn,hp⟩
  intro x hx j he
  subst x
  exact hn j ((mem_equilibria_iff_force _ _ _).1 (hU _ hx).1).2


end OMA.MaxwellGenericFinish

open OMA.MaxwellWeakProbe.Aux

theorem Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R9_H1_R1_H1_case1Proof :
    OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R9_H1_R1_H1_R1.H1 := by
  unfold OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R9_H1_R1_H1_R1.H1
  dsimp only
  intro n hn q a ha hq T hT
  cases n with
  | zero => omega
  | succ n =>
    let b : Fin ((n+1)/2) → E := fun j => EuclideanSpace.single 0 ((j.val : ℝ) + 1)
    apply OMA.MaxwellGenericFinish.transfer b q a ha hq T hT
    intro c hc
    obtain ⟨Q,A,hQ,hA,hQa,hAa,hs,hmeas⟩ := OMA.MaxwellGenericGrid.generic_grid n q c hc
    refine ⟨Q,A,hQ,hA,hQa 0 trivial,hAa 0 trivial,?_⟩
    exact hmeas.mono fun t h => ⟨h.2,fun j i => (hs t i j).symm,h.1⟩

end OMACombCase1


namespace OMACombCase2


/-! Plant rigid Morse equilibria near a direction-determining array and retain the old sample. -/


namespace OMA.MaxwellWeakProbe.Aux
open scoped RealInnerProductSpace
abbrev E := EuclideanSpace ℝ (Fin 3)

noncomputable def coulomb (v : E) : E := (‖v‖ ^ 3)⁻¹ • v
noncomputable def undo (w : E) : E := (Real.sqrt ‖w‖ ^ 3)⁻¹ • w

lemma norm_coulomb (v : E) : ‖coulomb v‖ = (‖v‖⁻¹)^2 := by
  by_cases h : v = 0
  · simp [h, coulomb]
  rw [coulomb, norm_smul, Real.norm_of_nonneg (by positivity)]
  field_simp [norm_ne_zero_iff.mpr h]

lemma undo_coulomb (v : E) : undo (coulomb v) = v := by
  by_cases h : v = 0
  · simp [h, coulomb, undo]
  rw [undo, norm_coulomb, Real.sqrt_sq (by positivity), coulomb, smul_smul]
  simp [norm_ne_zero_iff.mpr h]

lemma coulomb_undo (v : E) : coulomb (undo v) = v := by
  by_cases h : v = 0
  · simp [h, coulomb, undo]
  have hs := Real.sqrt_pos.mpr (norm_pos_iff.mpr h)
  have hn : ‖undo v‖ = (Real.sqrt ‖v‖)⁻¹ := by
    rw [undo, norm_smul, Real.norm_of_nonneg (by positivity)]
    field_simp
    nlinarith [Real.sq_sqrt (norm_nonneg v)]
  rw [coulomb, hn, undo, smul_smul]
  simp [hs.ne']

lemma coulomb_smooth {v : E} (h : v ≠ 0) : ContDiffAt ℝ 1 coulomb v := by
  have hn : ContDiffAt ℝ 1 (fun z : E => ‖z‖) v := contDiffAt_id.norm ℝ h
  exact ((hn.pow 3).inv (pow_ne_zero 3 (norm_ne_zero_iff.mpr h))).smul contDiffAt_id

lemma undo_smooth {v : E} (h : v ≠ 0) : ContDiffAt ℝ 1 undo v := by
  have hn : ContDiffAt ℝ 1 (fun z : E => ‖z‖) v := contDiffAt_id.norm ℝ h
  have hp := norm_pos_iff.mpr h
  exact (((hn.sqrt hp.ne').pow 3).inv (pow_ne_zero 3 (Real.sqrt_pos.mpr hp).ne')).smul contDiffAt_id


end OMA.MaxwellWeakProbe.Aux

namespace OMA.MaxwellWeakProbe.Scale
open OMA.MaxwellWeakProbe.Aux
lemma coulomb_positive_smul (r : ℝ) (hr : 0 < r) (x : E) :
    coulomb (r • x) = (r ^ 2)⁻¹ • coulomb x := by
  simp only [coulomb, norm_smul, Real.norm_eq_abs, abs_of_pos hr, mul_pow, mul_inv_rev, smul_smul]
  congr 1
  field_simp
end OMA.MaxwellWeakProbe.Scale

namespace OMA.MaxwellWeakProbe.Homogeneity
open OMA.MaxwellWeakProbe.Aux
/-- Differential of the Coulomb kernel respects its degree-minus-two homogeneity. -/
lemma coulomb_derivative_homogeneous (r : ℝ) (hr : 0 < r) (z v : E) (hz : z ≠ 0) :
    fderiv ℝ coulomb (r • z) (r • v) = (r ^ 2)⁻¹ • fderiv ℝ coulomb z v := by
  have hr0 : r ≠ 0 := ne_of_gt hr
  have hrz : r • z ≠ 0 := smul_ne_zero hr0 hz
  have h1 := (((coulomb_smooth hrz).differentiableAt one_ne_zero).hasFDerivAt).comp z
    ((hasFDerivAt_id z).const_smul r)
  have h2 := (((coulomb_smooth hz).differentiableAt one_ne_zero).hasFDerivAt).const_smul ((r ^ 2)⁻¹)
  have hf : (fun y : E => coulomb (r • y)) = fun y => (r ^ 2)⁻¹ • coulomb y :=
    funext (OMA.MaxwellWeakProbe.Scale.coulomb_positive_smul r hr)
  change HasFDerivAt (fun y : E => coulomb (r • y)) _ z at h1
  rw [hf] at h1
  have he := h1.unique h2
  have hv := congrArg (fun L : E →L[ℝ] E => L v) he
  simpa using hv


end OMA.MaxwellWeakProbe.Homogeneity

/-! The Coulomb probe kernel is locally invertible away from its pole and
its force and derivative have exact scaling under a weak probe. -/

namespace OMA.MaxwellWeakProbe
open OMA.MaxwellWeakProbe.Aux OMA.MaxwellWeakProbe.Homogeneity

/-- The derivative of the explicit inverse is a left inverse of the kernel derivative. -/
theorem kernel_derivative_left_inverse {v : E} (hv : v ≠ 0) :
    (fderiv ℝ undo (coulomb v)).comp (fderiv ℝ coulomb v) = 1 := by
  have hw : coulomb v ≠ 0 := by
    intro h
    have := undo_coulomb v
    exact hv (by simpa [h, undo] using this.symm)
  have hd := ((undo_smooth hw).differentiableAt one_ne_zero).hasFDerivAt.comp v
    ((coulomb_smooth hv).differentiableAt one_ne_zero).hasFDerivAt
  have he : undo ∘ coulomb = id := funext undo_coulomb
  rw [he] at hd
  apply ContinuousLinearMap.ext
  intro x
  exact congrArg (fun L : E →L[ℝ] E => L x) (hd.unique (hasFDerivAt_id v))

/-- The same derivative is a two-sided inverse. -/
theorem kernel_derivative_right_inverse {v : E} (hv : v ≠ 0) :
    (fderiv ℝ coulomb v).comp (fderiv ℝ undo (coulomb v)) = 1 := by
  have hw : coulomb v ≠ 0 := by
    intro h
    have := undo_coulomb v
    exact hv (by simpa [h, undo] using this.symm)
  have hc : HasFDerivAt coulomb (fderiv ℝ coulomb v) (undo (coulomb v)) := by
    simpa only [undo_coulomb] using ((coulomb_smooth hv).differentiableAt one_ne_zero).hasFDerivAt
  have hd := hc.comp (coulomb v) ((undo_smooth hw).differentiableAt one_ne_zero).hasFDerivAt
  have he : coulomb ∘ undo = id := funext coulomb_undo
  rw [he] at hd
  apply ContinuousLinearMap.ext
  intro x
  exact congrArg (fun L : E →L[ℝ] E => L x) (hd.unique (hasFDerivAt_id (coulomb v)))

/-- A probe of strength δ² at b, viewed at b+δv, has unscaled force K(v). -/
theorem probe_force (δ : ℝ) (hδ : 0 < δ) (b v : E) :
    (δ^2) • coulomb ((b + δ • v) - b) = coulomb v := by
  rw [add_sub_cancel_left, OMA.MaxwellWeakProbe.Scale.coulomb_positive_smul δ hδ, smul_smul]
  simp [pow_ne_zero 2 hδ.ne']

/-- The spatial derivative of that force is δ⁻¹ times DK(v). -/
theorem probe_derivative (δ : ℝ) (hδ : 0 < δ) (b v : E) (hv : v ≠ 0) :
    fderiv ℝ (fun x : E => (δ^2) • coulomb (x-b)) (b + δ • v) =
      δ⁻¹ • fderiv ℝ coulomb v := by
  have hd : δ • v ≠ 0 := smul_ne_zero hδ.ne' hv
  have hc : HasFDerivAt coulomb (fderiv ℝ coulomb (δ • v)) ((b + δ • v)-b) := by
    simpa using ((coulomb_smooth hd).differentiableAt one_ne_zero).hasFDerivAt
  have hf := (hc.comp (b + δ • v) ((hasFDerivAt_id (b + δ • v)).sub_const b)).const_smul (δ^2)
  change HasFDerivAt (fun x : E => (δ^2) • coulomb (x-b)) _ _ at hf
  rw [hf.fderiv]
  apply ContinuousLinearMap.ext
  intro w
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.sub_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.zero_apply, sub_zero]
  have hh := coulomb_derivative_homogeneous δ hδ v w hv
  rw [map_smul] at hh
  have he := congrArg (fun z : E => δ • z) hh
  simp only [smul_smul] at he
  have hcoeff : δ * (δ^2)⁻¹ = δ⁻¹ := by field_simp
  rw [hcoeff] at he
  simpa [pow_two] using he

end OMA.MaxwellWeakProbe

/-! The rank certificate for adding exact equilibrium probes. -/

namespace OMA.MaxwellProbeRank

open Filter
open scoped Topology

variable {J V E : Type*}
variable [NormedAddCommGroup V] [NormedSpace ℝ V]
variable [NormedAddCommGroup E] [NormedSpace ℝ E]

def probeMap (L : J → V →L[ℝ] E) (q : V) :
    (V × (J → ℝ)) →L[ℝ] (J → E) :=
  ContinuousLinearMap.pi fun j =>
    (L j).comp (ContinuousLinearMap.fst ℝ V (J → ℝ)) -
      ((ContinuousLinearMap.proj j).comp
        (ContinuousLinearMap.snd ℝ V (J → ℝ))).smulRight (L j q)

@[simp] theorem probeMap_apply (L : J → V →L[ℝ] E) (q : V)
    (z : V × (J → ℝ)) (j : J) :
    probeMap L q z j = L j z.1 - z.2 j • L j q := rfl

theorem probeMap_zero_iff (L : J → V →L[ℝ] E) (q : V)
    (hne : ∀ j, L j q ≠ 0)
    (hrank : ∀ v : V, (∀ j, ∃ t : ℝ, L j v = t • L j q) → ∃ t : ℝ, v = t • q)
    (z : V × (J → ℝ)) :
    probeMap L q z = 0 ↔ ∃ t : ℝ, z = t • (q, (fun _ : J => (1 : ℝ))) := by
  constructor
  · intro hz
    have hj (j : J) : L j z.1 = z.2 j • L j q := by
      have h := congrFun hz j
      exact sub_eq_zero.mp (by simpa only [probeMap_apply, Pi.zero_apply] using h)
    obtain ⟨t, ht⟩ := hrank z.1 (fun j => ⟨z.2 j, hj j⟩)
    refine ⟨t, Prod.ext ht ?_⟩
    funext j
    have he : z.2 j = t := by
      apply smul_left_injective ℝ (hne j)
      change z.2 j • L j q = t • L j q
      rw [← hj j, ht, map_smul]
    change z.2 j = t * 1
    simpa only [mul_one] using he
  · rintro ⟨t, rfl⟩
    ext j
    simp [map_smul]

theorem probeMap_ker_eq_span (L : J → V →L[ℝ] E) (q : V)
    (hne : ∀ j, L j q ≠ 0)
    (hrank : ∀ v : V, (∀ j, ∃ t : ℝ, L j v = t • L j q) → ∃ t : ℝ, v = t • q) :
    (probeMap L q).ker = Submodule.span ℝ {(q, (fun _ : J => (1 : ℝ)))} := by
  ext z
  change probeMap L q z = 0 ↔ _
  rw [Submodule.mem_span_singleton]
  exact (probeMap_zero_iff L q hne hrank z).trans
    ⟨fun ⟨t, h⟩ => ⟨t, h.symm⟩, fun ⟨t, h⟩ => ⟨t, h.symm⟩⟩

/-- A slice avoiding the distinguished kernel direction remains injective
after applying any sufficiently close linear map. -/
theorem eventually_injective_probeSlice [Fintype J] {X P : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    (L : J → V →L[ℝ] E) (q : V) (hne : ∀ j, L j q ≠ 0)
    (hrank : ∀ v : V, (∀ j, ∃ t : ℝ, L j v = t • L j q) → ∃ t : ℝ, v = t • q)
    (S : X →L[ℝ] (V × (J → ℝ))) (hS : Function.Injective S)
    (hslice : ∀ x : X, ∀ t : ℝ, S x = t • (q, (fun _ : J => (1 : ℝ))) → t = 0)
    {l : Filter P} {M : P → (V × (J → ℝ)) →L[ℝ] (J → E)}
    (hM : Tendsto M l (𝓝 (probeMap L q))) :
    ∀ᶠ p in l, Function.Injective ((M p).comp S) := by
  have hlim : Function.Injective ((probeMap L q).comp S) := by
    intro x y hxy
    have hzero : probeMap L q (S (x - y)) = 0 := by
      simpa only [ContinuousLinearMap.comp_apply, map_sub, sub_eq_zero] using hxy
    obtain ⟨t, ht⟩ := (probeMap_zero_iff L q hne hrank _).mp hzero
    have ht0 := hslice _ _ ht
    have hSzero : S (x - y) = S 0 := by simpa [ht0] using ht
    exact sub_eq_zero.mp (hS hSzero)
  have hc : Continuous (fun A : (V × (J → ℝ)) →L[ℝ] (J → E) => A.comp S) := by
    exact ((ContinuousLinearMap.compL ℝ X (V × (J → ℝ)) (J → E)).flip S).continuous
  have ht : Tendsto (fun p => (M p).comp S) l (𝓝 ((probeMap L q).comp S)) :=
    (hc.continuousAt.tendsto (x := probeMap L q)).comp hM
  exact ht (ContinuousLinearMap.isOpen_injective.mem_nhds hlim)

end OMA.MaxwellProbeRank

/-! Simultaneous implicit branches for probe equations with a block-diagonal
linearization. -/

open Filter
open scoped Topology

namespace OMA.MaxwellProbeImplicit

variable {U V : Type*}
  [NormedAddCommGroup U] [NormedSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

omit [CompleteSpace U] [CompleteSpace V] in
private theorem spatial_derivative {G : U × V → V} {p : U × V}
    (h : DifferentiableAt ℝ G p) :
    fderiv ℝ (fun u => G (p.1, u)) p.2 =
      (fderiv ℝ G p).comp (ContinuousLinearMap.inr ℝ U V) := by
  rcases p with ⟨t, u⟩
  exact (h.hasFDerivAt.comp u (hasFDerivAt_prodMk_right (𝕜 := ℝ) t u)).fderiv

/-- An implicit branch keeps the field zero and the spatial derivative invertible. -/
theorem implicit_branch (G : U × V → V) (t₀ : U) (u₀ : V)
    (hs : ContDiffAt ℝ 1 G (t₀, u₀)) (hz : G (t₀, u₀) = 0)
    (hinv : (fderiv ℝ (fun u => G (t₀, u)) u₀).IsInvertible) :
    ∃ u : U → V, u t₀ = u₀ ∧ ContDiffAt ℝ 1 u t₀ ∧
      ∀ᶠ t in 𝓝 t₀, G (t, u t) = 0 ∧
        (fderiv ℝ (fun v => G (t, v)) (u t)).IsInvertible := by
  let p : U × V := (t₀, u₀)
  change ContDiffAt ℝ 1 G p at hs
  change (fderiv ℝ (fun u => G (p.1, u)) p.2).IsInvertible at hinv
  rw [spatial_derivative (hs.differentiableAt one_ne_zero)] at hinv
  let u := hs.implicitFunction one_ne_zero hinv
  have hu : ContDiffAt ℝ 1 u t₀ := hs.contDiffAt_implicitFunction one_ne_zero hinv
  have hu₀ : u t₀ = u₀ := hs.implicitFunction_apply_self one_ne_zero hinv
  refine ⟨u, hu₀, hu, ?_⟩
  have hcont : ContinuousAt (fun z : U × V =>
      (fderiv ℝ G z).comp (ContinuousLinearMap.inr ℝ U V)) p := by
    have hdf := (hs.fderiv_right (m := 0) (by simp)).continuousAt
    fun_prop
  have hopen : IsOpen {L : V →L[ℝ] V | L.IsInvertible} := ContinuousLinearEquiv.isOpen
  have hinvNear := hcont.tendsto (hopen.mem_nhds hinv)
  have hdiff : ∀ᶠ z in 𝓝 p, DifferentiableAt ℝ G z :=
    (hs.eventually (by norm_num)).mono fun z h => h.differentiableAt one_ne_zero
  have ht : Tendsto (fun t => (t, u t)) (𝓝 t₀) (𝓝 p) :=
    tendsto_id.prodMk_nhds (hu.continuousAt.tendsto.trans (by rw [hu₀]))
  filter_upwards [hs.eventually_apply_implicitFunction one_ne_zero hinv, ht hinvNear, ht hdiff]
    with t hEq hInv hDiff
  exact ⟨hEq.trans hz, spatial_derivative hDiff ▸ hInv⟩

/-- If each equation's spatial derivative acts only on its corresponding
probe variable, invertibility of the individual blocks suffices. -/
theorem simultaneous_probes {ι : Type*} [Fintype ι]
    (G : U × (ι → V) → (ι → V)) (t₀ : U) (u₀ : ι → V)
    (A : ι → V ≃L[ℝ] V)
    (hs : ContDiffAt ℝ 1 G (t₀, u₀)) (hz : ∀ i, G (t₀, u₀) i = 0)
    (hblocks : ∀ i, HasFDerivAt (fun u => G (t₀, u) i)
      ((A i : V →L[ℝ] V).comp (ContinuousLinearMap.proj i)) u₀) :
    ∃ u : U → (ι → V), u t₀ = u₀ ∧ ContDiffAt ℝ 1 u t₀ ∧
      ∀ᶠ t in 𝓝 t₀, (∀ i, G (t, u t) i = 0) ∧
        (fderiv ℝ (fun v => G (t, v)) (u t)).IsInvertible := by
  let L := ContinuousLinearEquiv.piCongrRight A
  have hL : HasFDerivAt (fun u => G (t₀, u)) (L : (ι → V) →L[ℝ] (ι → V)) u₀ := by
    apply hasFDerivAt_pi''
    intro i
    exact hblocks i
  have hInv : (fderiv ℝ (fun u => G (t₀, u)) u₀).IsInvertible := ⟨L, hL.fderiv.symm⟩
  obtain ⟨u, hu₀, hu, heq⟩ := implicit_branch G t₀ u₀ hs (funext hz) hInv
  refine ⟨u, hu₀, hu, heq.mono ?_⟩
  intro t ht
  exact ⟨fun i => congrFun ht.1 i, ht.2⟩

/-- Finitely many simple zeros continue under the same parameter. Their
continuations stay distinct and avoid any finite set of continuously moving
sites that they originally avoided. -/
theorem persistent_sample {ι κ : Type*} [Fintype ι] [Fintype κ]
    (G : U × V → V) (t₀ : U) (x₀ : ι → V) (a : U → κ → V)
    (hinit : Function.Injective x₀) (hsite : ∀ j, ContinuousAt (fun t => a t j) t₀)
    (haway : ∀ i j, x₀ i ≠ a t₀ j)
    (hs : ∀ i, ContDiffAt ℝ 1 G (t₀, x₀ i)) (hz : ∀ i, G (t₀, x₀ i) = 0)
    (hinv : ∀ i, (fderiv ℝ (fun v => G (t₀, v)) (x₀ i)).IsInvertible) :
    ∃ x : ι → U → V, (∀ i, x i t₀ = x₀ i ∧ ContDiffAt ℝ 1 (x i) t₀) ∧
      ∀ᶠ t in 𝓝 t₀, Function.Injective (fun i => x i t) ∧
        (∀ i j, x i t ≠ a t j) ∧
        ∀ i, G (t, x i t) = 0 ∧ (fderiv ℝ (fun v => G (t, v)) (x i t)).IsInvertible := by
  choose x hbase hsmooth heq using fun i => implicit_branch G t₀ (x₀ i) (hs i) (hz i) (hinv i)
  have hcont (i : ι) : Tendsto (x i) (𝓝 t₀) (𝓝 (x₀ i)) := by
    rw [← hbase i]
    exact (hsmooth i).continuousAt
  have hInjective : ∀ᶠ t in 𝓝 t₀, Function.Injective (fun i => x i t) := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro j
    by_cases hij : i = j
    · exact Eventually.of_forall (fun _ _ => hij)
    · have hne : (x₀ i, x₀ j) ∈ (Set.diagonal V)ᶜ :=
        fun he => hij (hinit he)
      filter_upwards [(hcont i).prodMk_nhds (hcont j)
        (isClosed_diagonal.isOpen_compl.mem_nhds hne)] with t ht
      exact fun eq => False.elim (ht eq)
  have hAway : ∀ᶠ t in 𝓝 t₀, ∀ i j, x i t ≠ a t j := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro j
    have hn : (x₀ i, a t₀ j) ∈ (Set.diagonal V)ᶜ := haway i j
    exact (hcont i).prodMk_nhds (hsite j).tendsto
      (isClosed_diagonal.isOpen_compl.mem_nhds hn)
  refine ⟨x, fun i => ⟨hbase i, hsmooth i⟩, ?_⟩
  exact hInjective.and (hAway.and (eventually_all.mpr heq))

end OMA.MaxwellProbeImplicit

/-! Rigidity of the perturbed strength equations with one normalization.
The strength vector includes the probe weights in units of their common scale. -/
namespace OMA.MaxwellProbeRigidity
open Filter OMA.MaxwellProbeRank
open scoped Topology

theorem eventually_rigid {V E J P : Type*} [Fintype J]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : J → V →L[ℝ] E) (q : V) (hne : ∀ j, L j q ≠ 0)
    (hrank : ∀ v : V, (∀ j, ∃ t : ℝ, L j v = t • L j q) → ∃ t : ℝ, v = t • q)
    (normCoord : (V × (J → ℝ)) →L[ℝ] ℝ)
    (hnorm : normCoord (q, (fun _ : J => (1 : ℝ))) = 1)
    {l : Filter P} (M : P → (V × (J → ℝ)) →L[ℝ] (J → E))
    (hM : Tendsto M l (𝓝 (probeMap L q)))
    (hzero : ∀ᶠ p in l, M p (q, (fun _ : J => (1 : ℝ))) = 0) :
    ∀ᶠ p in l, ∀ z, M p z = 0 ↔ ∃ t : ℝ, z = t • (q, (fun _ : J => (1 : ℝ))) := by
  let s := (q, (fun _ : J => (1 : ℝ)))
  have hs : normCoord s = 1 := hnorm
  have hslice (x : normCoord.ker) (t : ℝ) (he : normCoord.ker.subtypeL x = t • s) : t = 0 := by
    have h := congrArg normCoord he
    have hx : normCoord (x : V × (J → ℝ)) = 0 := x.property
    change normCoord (x : V × (J → ℝ)) = normCoord (t • s) at h
    rw [hx, map_smul, hs, smul_eq_mul, mul_one] at h
    exact h.symm
  have hi := eventually_injective_probeSlice L q hne hrank normCoord.ker.subtypeL
    Subtype.val_injective hslice hM
  filter_upwards [hi, hzero] with p hp hz
  intro z
  constructor
  · intro h
    let y : normCoord.ker := ⟨z - normCoord z • s, by
      change normCoord (z - normCoord z • s) = 0
      rw [map_sub, map_smul, hs, smul_eq_mul, mul_one, sub_self]⟩
    have hy : (M p).comp normCoord.ker.subtypeL y = (M p).comp normCoord.ker.subtypeL 0 := by
      change M p (z - normCoord z • s) = M p 0
      change M p s = 0 at hz
      rw [map_sub, map_smul, hz, smul_zero, h, map_zero, sub_zero]
    have he := congrArg (fun u : normCoord.ker => (u : V × (J → ℝ))) (hp hy)
    exact ⟨normCoord z, sub_eq_zero.mp he⟩
  · rintro ⟨t, rfl⟩
    rw [map_smul, hz, smul_zero]

/-- Eliminating the diagonal force with the measured equilibrium equation
leaves only differences of probe-strength multipliers. -/
theorem eliminate_self {J E : Type*} [Fintype J] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (j : J) (C : J → E) (w : J → ℝ) (f g : E) (h : f + ∑ k, C k = 0) :
    g + ∑ k, w k • C k = g - w j • f + ∑ k, (w k - w j) • C k := by
  have hf : ∑ k, C k = -f := by rw [← add_right_inj f]; simpa [add_comm] using h
  simp only [sub_smul, Finset.sum_sub_distrib, ← Finset.smul_sum, hf, smul_neg]
  abel

/-- Off-diagonal entries alone measure the error in one force row. -/
theorem row_error {J E : Type*} [Fintype J] [DecidableEq J]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (j : J) (C : J → E) (w : J → ℝ)
    (W : ℝ) (hw : ∀ i, ‖w i‖ ≤ W) :
    ‖∑ k, (w k - w j) • C k‖ ≤ (2 * W) * ∑ k ∈ Finset.univ.erase j, ‖C k‖ := by
  have he := Finset.sum_erase_add (s := (Finset.univ : Finset J))
    (fun k => (w k - w j) • C k) (Finset.mem_univ j)
  simp only [sub_self, zero_smul, add_zero] at he
  rw [← he, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [norm_smul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  linarith [norm_sub_le (w k) (w j), hw k, hw j]

/-- The gap on the normalization slice supplies a finite perturbation
certificate and also controls the distance from an approximate null vector. -/
theorem residual_gap {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (A R : X →L[ℝ] Y)
    (coord : X →L[ℝ] ℝ) (s : X) (hn : coord s = 1) (hr : R s = 0)
    (σ ε : ℝ) (hgap : ∀ y, coord y = 0 → σ * ‖y‖ ≤ ‖A y‖)
    (herr : ‖A - R‖ ≤ ε) (z : X) :
    (σ - ε) * ‖z - coord z • s‖ ≤ ‖R z‖ := by
  let y := z - coord z • s
  have hy : coord y = 0 := by simp [y, hn]
  have hRy : R y = R z := by simp [y, hr]
  have he := (A - R).le_opNorm y
  have hε := mul_le_mul_of_nonneg_right herr (norm_nonneg y)
  have htriangle : ‖A y‖ ≤ ‖(A - R) y‖ + ‖R y‖ := by
    simpa using norm_add_le (A y - R y) (R y)
  change (σ - ε) * ‖y‖ ≤ ‖R z‖
  rw [← hRy, sub_mul]
  linarith [hgap y hy]

/-- Uniform off-diagonal interaction sums bound the operator-norm change of
the physical force map, after using the actual balance at each anchor. -/
theorem interaction_bound {J V E : Type*} [Fintype J] [DecidableEq J]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : J → V →L[ℝ] E) (q : V) (C : J → J → E)
    (R : (V × (J → ℝ)) →L[ℝ] (J → E))
    (hR : ∀ z j, R z j = L j z.1 + ∑ k, z.2 k • C j k)
    (hzero : ∀ j, L j q + ∑ k, C j k = 0)
    (ε : ℝ) (hε : 0 ≤ ε) (hs : ∀ j, ∑ k ∈ Finset.univ.erase j, ‖C j k‖ ≤ ε) :
    ‖probeMap L q - R‖ ≤ 2 * ε := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro z
  apply (pi_norm_le_iff_of_nonneg (by positivity)).2
  intro j
  change ‖probeMap L q z j - R z j‖ ≤ _
  rw [probeMap_apply, hR, eliminate_self j (C j) z.2 (L j q) (L j z.1) (hzero j),
    sub_add_eq_sub_sub, sub_self, zero_sub, norm_neg]
  calc
    _ ≤ (2 * ‖z‖) * ∑ k ∈ Finset.univ.erase j, ‖C j k‖ :=
      row_error j (C j) z.2 ‖z‖ fun i => (norm_le_pi_norm z.2 i).trans (norm_snd_le z)
    _ ≤ (2 * ‖z‖) * ε := mul_le_mul_of_nonneg_left (hs j) (by positivity)
    _ = _ := by ring

/-- A one-dimensional nullspace yields a positive quantitative gap on
every normalized complementary slice, including when the slice is trivial. -/
theorem slice_gap {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (A : X →L[ℝ] Y) (coord : X →L[ℝ] ℝ) (s : X) (hn : coord s = 1)
    (hk : ∀ x, A x = 0 → ∃ t : ℝ, x = t • s) :
    ∃ σ : ℝ, 0 < σ ∧ ∀ y, coord y = 0 → σ * ‖y‖ ≤ ‖A y‖ := by
  let B := A.comp coord.ker.subtypeL
  have hi : Function.Injective B := by
    intro u v huv
    let x := u - v
    have hx : A (x : X) = 0 := by
      change B (u - v) = 0
      rw [map_sub, huv, sub_self]
    obtain ⟨t, ht⟩ := hk _ hx
    have hcoord : coord (x : X) = 0 := x.property
    rw [ht, map_smul, hn, smul_eq_mul, mul_one] at hcoord
    apply sub_eq_zero.mp
    apply Subtype.ext
    change (x : X) = (0 : X)
    simpa only [hcoord, zero_smul] using ht
  obtain ⟨K, hK, hb⟩ := B.toLinearMap.injective_iff_antilipschitz.mp hi
  have hp : 0 < (K : ℝ) := hK
  refine ⟨(K : ℝ)⁻¹, inv_pos.mpr hp, ?_⟩
  intro y hy
  let x : coord.ker := ⟨y, hy⟩
  have hx := ZeroHomClass.bound_of_antilipschitz B hb x
  change ‖y‖ ≤ (K : ℝ) * ‖A y‖ at hx
  rwa [inv_mul_le_iff₀ hp]

/-- All exact planted arrays with sufficiently weak off-diagonal forces
inherit the measured strength line. The threshold only depends on the old
measurements, the original strengths, and the normalization. -/
theorem rigid_of_small_interactions {J V E : Type*} [Fintype J] [DecidableEq J]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : J → V →L[ℝ] E) (q : V) (hne : ∀ j, L j q ≠ 0)
    (hrank : ∀ v : V, (∀ j, ∃ t : ℝ, L j v = t • L j q) → ∃ t : ℝ, v = t • q)
    (coord : (V × (J → ℝ)) →L[ℝ] ℝ)
    (hn : coord (q, (fun _ : J => (1 : ℝ))) = 1) :
    ∃ η : ℝ, 0 < η ∧ ∀ (C : J → J → E) (R : (V × (J → ℝ)) →L[ℝ] (J → E)),
      (∀ z j, R z j = L j z.1 + ∑ k, z.2 k • C j k) →
      (∀ j, L j q + ∑ k, C j k = 0) →
      (∀ j, ∑ k ∈ Finset.univ.erase j, ‖C j k‖ ≤ η) →
      ∀ z, R z = 0 ↔ ∃ t : ℝ, z = t • (q, (fun _ : J => (1 : ℝ))) := by
  let s := (q, (fun _ : J => (1 : ℝ)))
  obtain ⟨σ, hσ, hgap⟩ := slice_gap (probeMap L q) coord s hn
    (fun x => (probeMap_zero_iff L q hne hrank x).mp)
  refine ⟨σ / 4, by positivity, ?_⟩
  intro C R hR hz hs z
  have hr : R s = 0 := by
    funext j
    simpa [s, hR] using hz j
  have he := interaction_bound L q C R hR hz (σ / 4) (by positivity) hs
  constructor
  · intro h
    have hg := residual_gap (probeMap L q) R coord s hn hr σ _ hgap he z
    rw [h, norm_zero] at hg
    have hdist : ‖z - coord z • s‖ ≤ 0 := by
      by_contra! hp
      exact (not_lt_of_ge hg) (mul_pos (by linarith) hp)
    exact ⟨coord z, sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hdist (norm_nonneg _)))⟩
  · rintro ⟨t, rfl⟩
    change R (t • s) = 0
    rw [map_smul, hr, smul_zero]

/-- Moving weak poles have vanishing off-diagonal row sums. Anchors can
be arbitrarily placed, provided they are distinct at the limiting parameter. -/
theorem weak_interactions {J E : Type*} [Fintype J] [DecidableEq J]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (b : J → E) (hb : Function.Injective b)
    (c : ℝ → J → E) (hc : ∀ k, Tendsto (fun δ => c δ k) (𝓝 0) (𝓝 (b k)))
    (η : ℝ) (hη : 0 < η) :
    ∀ᶠ δ : ℝ in 𝓝 0, ∀ j, ∑ k ∈ Finset.univ.erase j,
      ‖δ ^ 2 • ((‖b j - c δ k‖ ^ 3)⁻¹ • (b j - c δ k))‖ ≤ η := by
  apply eventually_all.mpr
  intro j
  have hj (k : J) (hk : k ∈ Finset.univ.erase j) :
      Tendsto (fun δ : ℝ => ‖δ ^ 2 • ((‖b j - c δ k‖ ^ 3)⁻¹ • (b j - c δ k))‖)
        (𝓝 0) (𝓝 0) := by
    have hdiff := (tendsto_const_nhds (x := b j)).sub (hc k)
    have hne : b j - b k ≠ 0 := sub_ne_zero.mpr (fun h => (Finset.mem_erase.mp hk).1 (hb h).symm)
    have hK := ((hdiff.norm.pow 3).inv₀ (pow_ne_zero 3 (norm_ne_zero_iff.mpr hne))).smul hdiff
    have hid : Tendsto (fun δ : ℝ => δ) (𝓝 0) (𝓝 0) := tendsto_id
    simpa using ((hid.pow 2).smul hK).norm
  have ht : Tendsto (fun δ : ℝ => ∑ k ∈ Finset.univ.erase j,
      ‖δ ^ 2 • ((‖b j - c δ k‖ ^ 3)⁻¹ • (b j - c δ k))‖) (𝓝 0) (𝓝 0) := by
    simpa using tendsto_finsetSum (Finset.univ.erase j) hj
  exact (ht.eventually_lt_const hη).mono fun _ h => h.le

/-- Exact anchor force measurements of physical weak probes determine all
strength multipliers up to common scale for every sufficiently small positive
parameter. The old field evaluations are represented by the linear maps L. -/
theorem planted_strengths {J V E : Type*} [Fintype J] [DecidableEq J]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : J → V →L[ℝ] E) (q : V) (hne : ∀ j, L j q ≠ 0)
    (hrank : ∀ v : V, (∀ j, ∃ t : ℝ, L j v = t • L j q) → ∃ t : ℝ, v = t • q)
    (coord : (V × (J → ℝ)) →L[ℝ] ℝ) (hn : coord (q, (fun _ : J => (1 : ℝ))) = 1)
    (b : J → E) (hb : Function.Injective b) (c : ℝ → J → E)
    (hc : ∀ k, Tendsto (fun δ => c δ k) (𝓝 0) (𝓝 (b k))) :
    let C := fun (δ : ℝ) j k => δ ^ 2 • ((‖b j - c δ k‖ ^ 3)⁻¹ • (b j - c δ k))
    (∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ j, L j q + ∑ k, C δ j k = 0) →
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ (z : V × (J → ℝ)),
      (∀ j, L j z.1 + ∑ k, z.2 k • C δ j k = 0) ↔
        ∃ t : ℝ, z = t • (q, (fun _ : J => (1 : ℝ))) := by
  intro C hz
  obtain ⟨η, hη, hcert⟩ := rigid_of_small_interactions L q hne hrank coord hn
  have hs := (weak_interactions b hb c hc η hη).filter_mono
    (show 𝓝[>] (0 : ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
  filter_upwards [hs, hz] with δ hδ hzero
  let R : (V × (J → ℝ)) →L[ℝ] (J → E) := ContinuousLinearMap.pi fun j =>
    (L j).comp (ContinuousLinearMap.fst ℝ V (J → ℝ)) +
    ∑ k : J, ((ContinuousLinearMap.proj k).comp
      (ContinuousLinearMap.snd ℝ V (J → ℝ))).smulRight (C δ j k)
  have hR (z : V × (J → ℝ)) (j : J) : R z j = L j z.1 + ∑ k, z.2 k • C δ j k := by
    simp [R]
  intro z
  rw [← hcert (C δ) R hR hzero hδ z]
  exact ⟨fun h => funext fun j => (hR z j).trans (h j), fun h j =>
    (hR z j).symm.trans (congrFun h j)⟩

end OMA.MaxwellProbeRigidity

/-! Distinctness and pole avoidance for simultaneous moving probe sites. -/
namespace OMA.MaxwellProbeSites
open Filter
open scoped Topology

theorem distinct_probes {n m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : Fin n → E) (b : Fin m → E) (v : ℝ → Fin m → E)
    (ha : Function.Injective a) (hb : Function.Injective b) (hab : ∀ j i, b j ≠ a i)
    (hc : ∀ j, ContinuousAt (fun δ => v δ j) 0) (hv : ∀ j, v 0 j ≠ 0) :
    let sites := fun δ : ℝ => Fin.addCases a (fun j => b j + δ • v δ j)
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), Function.Injective (sites δ) ∧ ∀ j k, b j ≠ sites δ k := by
  intro sites
  have ht (k : Fin (n + m)) : ContinuousAt (fun δ => sites δ k) 0 := by
    refine Fin.addCases (fun i => ?_) (fun j => ?_) k
    · simpa [sites] using (continuousAt_const : ContinuousAt (fun _ : ℝ => a i) 0)
    · simp only [sites, Fin.addCases_right]
      fun_prop (disch := exact hc j)
  have hi : Function.Injective (sites 0) := by
    intro k l h
    revert h
    refine Fin.addCases (fun i => ?_) (fun j => ?_) k <;>
      refine Fin.addCases (fun t => ?_) (fun u => ?_) l
    · simp [sites, ha.eq_iff]
    · simp [sites, Ne.symm (hab u i)]
    · simp [sites, hab j t]
    · simp [sites, hb.eq_iff]
  have hi' : ∀ᶠ δ in 𝓝 (0 : ℝ), Function.Injective (sites δ) := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro j
    by_cases h : i = j
    · exact Eventually.of_forall (fun _ _ => h)
    · have hd : (sites 0 i, sites 0 j) ∈ (Set.diagonal E)ᶜ := hi.ne h
      filter_upwards [(ht i).tendsto.prodMk_nhds (ht j).tendsto
        (isClosed_diagonal.isOpen_compl.mem_nhds hd)] with δ hneq
      exact fun eq => False.elim (hneq eq)
  refine (hi'.filter_mono nhdsWithin_le_nhds).and ?_
  apply eventually_all.mpr
  intro j
  apply eventually_all.mpr
  intro k
  refine Fin.addCases (fun i => ?_) (fun l => ?_) k
  · exact Eventually.of_forall fun δ => by simpa [sites] using hab j i
  · by_cases hj : j = l
    · subst l
      have hpos : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ := self_mem_nhdsWithin
      filter_upwards [hpos, ((hc j).eventually_ne (hv j)).filter_mono nhdsWithin_le_nhds]
        with δ hδ hne
      simpa [sites] using smul_ne_zero hδ.ne' hne
    · have hne : sites 0 (Fin.natAdd n l) ≠ b j := by simpa [sites] using hb.ne (Ne.symm hj)
      exact (((ht _).eventually_ne hne).filter_mono nhdsWithin_le_nhds).mono fun _ h => h.symm

end OMA.MaxwellProbeSites

/-! Conversion from normalized probe multipliers to physical strengths. -/
namespace OMA.MaxwellProbeWeights
open OMA.MaxwellWeakProbe.Aux

/-- One old site's nonzero strength supplies a normalization for the rank
criterion, even when no probe is needed. -/
noncomputable def normalize {n m : ℕ} (q : Fin n → ℝ) (i : Fin n) :
    ((Fin n → ℝ) × (Fin m → ℝ)) →L[ℝ] ℝ :=
  (q i)⁻¹ • ((ContinuousLinearMap.proj i).comp
    (ContinuousLinearMap.fst ℝ (Fin n → ℝ) (Fin m → ℝ)))

theorem normalize_apply {n m : ℕ} (q : Fin n → ℝ) (i : Fin n) (hi : q i ≠ 0) :
    normalize (m := m) q i (q, fun _ => 1) = 1 := by
  change (q i)⁻¹ * q i = 1
  exact inv_mul_cancel₀ hi

/-- Force evaluation at one physical anchor is linear in the old strengths. -/
noncomputable def measure {n : ℕ} (a : Fin n → E) (b : E) : (Fin n → ℝ) →L[ℝ] E :=
  ∑ i : Fin n, (ContinuousLinearMap.proj i).smulRight (coulomb (b - a i))

@[simp] theorem measure_apply {n : ℕ} (a : Fin n → E) (b : E) (q : Fin n → ℝ) :
    measure a b q = ∑ i, q i • coulomb (b - a i) := by simp [measure]

/-- Testing the enlarged array with arbitrary physical strengths is equivalent
to testing old strengths and relative probe multipliers. The resulting strength
line has a representative with every new charge exactly one. -/
theorem normalize_physical_kernel {n m : ℕ} {J : Type*} (a : Fin n → E) (c : Fin m → E)
    (b : J → E) (q : Fin n → ℝ) (τ : ℝ) (hτ : τ ≠ 0)
    (hker : ∀ (z : (Fin n → ℝ) × (Fin m → ℝ)),
      (∀ j, measure a (b j) z.1 + ∑ k, z.2 k • (τ • coulomb (b j - c k)) = 0) ↔
        ∃ t : ℝ, z = t • (q, (fun _ : Fin m => (1 : ℝ)))) (u : Fin (n + m) → ℝ) :
    (∀ j, ∑ k, u k • coulomb (b j - Fin.addCases a c k) = 0) ↔
      ∃ s : ℝ, u = s • Fin.addCases (fun i => (q i) / τ) (fun _ => (1 : ℝ)) := by
  let z : (Fin n → ℝ) × (Fin m → ℝ) :=
    (fun i => u (Fin.castAdd m i), fun k => u (Fin.natAdd n k) / τ)
  have hsum (j : J) : (∑ k, u k • coulomb (b j - Fin.addCases a c k)) =
      measure a (b j) z.1 + ∑ k, z.2 k • (τ • coulomb (b j - c k)) := by
    rw [Fin.sum_univ_add, measure_apply]
    simp [z, smul_smul, hτ]
  constructor
  · intro hu
    obtain ⟨t, ht⟩ := (hker z).mp fun j => (hsum j).symm.trans (hu j)
    refine ⟨t * τ, funext fun k => ?_⟩
    refine Fin.addCases (fun i => ?_) (fun j => ?_) k
    · have h := congrArg (fun w : (Fin n → ℝ) × (Fin m → ℝ) => w.1 i) ht
      simp only [Pi.smul_apply, Fin.addCases_left, smul_eq_mul]
      change u (Fin.castAdd m i) = t * q i at h
      rw [h]
      field_simp
    · have h := congrArg (fun w : (Fin n → ℝ) × (Fin m → ℝ) => w.2 j) ht
      change u (Fin.natAdd n j) / τ = t * 1 at h
      simpa using (div_eq_iff hτ).mp h
  · rintro ⟨s, hs⟩
    have hz : z = (s / τ) • (q, (fun _ : Fin m => (1 : ℝ))) := by
      apply Prod.ext <;> funext k <;> (simp [z, hs]; try ring)
    have hz' := (hker z).mpr ⟨s / τ, hz⟩
    exact fun j => (hsum j).trans (hz' j)

end OMA.MaxwellProbeWeights

/-! Simultaneous local planting of fixed anchor equilibria by weak charges. -/

namespace OMA.MaxwellPlantProbes
open OMA.MaxwellWeakProbe.Aux OMA.MaxwellWeakProbe OMA.MaxwellProbeImplicit Filter
open scoped Topology BigOperators

noncomputable def equations {m : ℕ} (b f : Fin m → E)
    (z : ℝ × (Fin m → E)) (j : Fin m) : E :=
  coulomb (z.2 j) - f j - (z.1^2) • ∑ i ∈ Finset.univ.erase j,
    coulomb (b j - b i - z.1 • z.2 i)

lemma undo_ne_zero {w : E} (hw : w ≠ 0) : undo w ≠ 0 := by
  intro h
  have he := coulomb_undo w
  apply hw
  simpa [h, coulomb] using he.symm

/-- The kernel derivative at a nonzero argument is a continuous linear equivalence. -/
noncomputable def kernelEquiv (v : E) (hv : v ≠ 0) : E ≃L[ℝ] E := by
  let L := fderiv ℝ coulomb v
  let M := fderiv ℝ undo (coulomb v)
  have hl : Function.LeftInverse M L := by
    intro x
    have h := congrArg (fun T : E →L[ℝ] E => T x) (kernel_derivative_left_inverse hv)
    simpa [L, M] using h
  have hr : Function.RightInverse M L := by
    intro x
    have h := congrArg (fun T : E →L[ℝ] E => T x) (kernel_derivative_right_inverse hv)
    simpa [L, M] using h
  exact ContinuousLinearEquiv.ofBijective L
    (LinearMap.ker_eq_bot.mpr hl.injective) (LinearMap.range_eq_top.mpr hr.surjective)

/-- The concrete, jointly regularized force equations admit simultaneous C¹
branches of displacements at every finite set of distinct anchors carrying
nonzero background force. -/
theorem plant_regularized {m : ℕ} (b f : Fin m → E)
    (hb : Function.Injective b) (hf : ∀ j, f j ≠ 0) :
    ∃ v : ℝ → (Fin m → E), (∀ j, v 0 j = undo (f j)) ∧
      ContDiffAt ℝ 1 v 0 ∧
      ∀ᶠ δ in 𝓝 (0 : ℝ), (∀ j, equations b f (δ, v δ) j = 0) ∧
        (fderiv ℝ (fun w => equations b f (δ, w)) (v δ)).IsInvertible := by
  classical
  let v0 : Fin m → E := fun j => undo (f j)
  have hv0 (j : Fin m) : v0 j ≠ 0 := undo_ne_zero (hf j)
  let G := equations b f
  have hs : ContDiffAt ℝ 1 G (0, v0) := by
    apply contDiffAt_pi.mpr
    intro j
    unfold G equations
    have hv : ContDiffAt ℝ 1 (fun z : ℝ × (Fin m → E) => z.2 j) (0, v0) := by fun_prop
    have hc : ContDiffAt ℝ 1 (fun z : ℝ × (Fin m → E) => coulomb (z.2 j)) (0, v0) := by
      simpa only [Function.comp_def] using (coulomb_smooth (hv0 j)).comp (0, v0) hv
    have hsum : ContDiffAt ℝ 1 (fun z : ℝ × (Fin m → E) =>
        ∑ i ∈ Finset.univ.erase j, coulomb (b j - b i - z.1 • z.2 i)) (0,v0) := by
      apply ContDiffAt.sum
      intro i hi
      have hij : i ≠ j := (Finset.mem_erase.mp hi).1
      have hn : b j - b i ≠ 0 := sub_ne_zero.mpr (fun h => hij (hb h.symm))
      have hi' : ContDiffAt ℝ 1 (fun z : ℝ × (Fin m → E) => b j - b i - z.1 • z.2 i) (0,v0) := by fun_prop
      have hc' : ContDiffAt ℝ 1 coulomb ((fun z : ℝ × (Fin m → E) => b j - b i - z.1 • z.2 i) (0,v0)) := by
        simpa using (coulomb_smooth hn)
      simpa only [Function.comp_def] using hc'.comp (0,v0) hi'
    exact (hc.sub contDiffAt_const).sub ((by fun_prop : ContDiffAt ℝ 1 (fun z : ℝ × (Fin m → E) => z.1^2) (0,v0)).smul hsum)
  have hz (j : Fin m) : G (0, v0) j = 0 := by
    simp [G, equations, v0, coulomb_undo]
  let A : Fin m → E ≃L[ℝ] E := fun j => kernelEquiv (v0 j) (hv0 j)
  have hblocks (j : Fin m) : HasFDerivAt (fun w => G (0, w) j)
      ((A j : E →L[ℝ] E).comp (ContinuousLinearMap.proj j)) v0 := by
    have hh := (((coulomb_smooth (hv0 j)).differentiableAt one_ne_zero).hasFDerivAt.comp v0
      (ContinuousLinearMap.proj j : (Fin m → E) →L[ℝ] E).hasFDerivAt).sub_const (f j)
    simpa [G, equations, A, kernelEquiv, ContinuousLinearEquiv.coe_ofBijective] using hh
  obtain ⟨v, hv, hcont, heq⟩ := simultaneous_probes G 0 v0 A hs hz hblocks
  exact ⟨v, fun j => congrFun hv j, hcont, heq⟩

/-- The force at each anchor after adding all probes of strength δ². -/
noncomputable def physicalForce {m : ℕ} (b f : Fin m → E)
    (δ : ℝ) (v : Fin m → E) (j : Fin m) : E :=
  f j + ∑ i, (δ^2) • coulomb (b j - (b i + δ • v i))

lemma coulomb_neg (x : E) : coulomb (-x) = -coulomb x := by
  simp [coulomb]

/-- On positive δ the regularized equations are exactly the negative of
physical force, including the self probe. -/
theorem physical_eq_neg_equations {m : ℕ} (b f : Fin m → E)
    (δ : ℝ) (hδ : 0 < δ) (v : Fin m → E) (j : Fin m) :
    physicalForce b f δ v j = -equations b f (δ,v) j := by
  classical
  have hself : (δ^2) • coulomb (b j - (b j + δ • v j)) = -coulomb (v j) := by
    have hp := probe_force δ hδ (0 : E) (v j)
    simp only [zero_add, sub_zero] at hp
    have he : b j - (b j + δ • v j) = -(δ • v j) := by abel
    rw [he, coulomb_neg, smul_neg, hp]
  unfold physicalForce equations
  rw [← Finset.add_sum_erase Finset.univ (fun i => (δ^2) • coulomb (b j - (b i + δ • v i))) (Finset.mem_univ j)]
  rw [hself, ← Finset.smul_sum]
  have heq : (∑ i ∈ Finset.univ.erase j, coulomb (b j - (b i + δ • v i))) =
      ∑ i ∈ Finset.univ.erase j, coulomb (b j - b i - δ • v i) := by
    apply Finset.sum_congr rfl
    intro i hi
    congr 1
    abel
  rw [heq]
  abel

/-- All fixed anchors have zero physical force for every sufficiently small
positive δ along the simultaneous branch. -/
theorem plant_physical {m : ℕ} (b f : Fin m → E)
    (hb : Function.Injective b) (hf : ∀ j, f j ≠ 0) :
    ∃ v : ℝ → (Fin m → E), (∀ j, v 0 j = undo (f j)) ∧
      ContDiffAt ℝ 1 v 0 ∧
      ∀ᶠ δ in 𝓝 (0 : ℝ), 0 < δ → ∀ j, physicalForce b f δ (v δ) j = 0 := by
  obtain ⟨v,hv,hcont,heq⟩ := plant_regularized b f hb hf
  refine ⟨v,hv,hcont,?_⟩
  filter_upwards [heq] with δ hδ hp j
  rw [physical_eq_neg_equations b f δ hp]
  simp [hδ.1 j]

end OMA.MaxwellPlantProbes

/-! The probe's own derivative dominates at an exact anchor. -/

namespace OMA.MaxwellProbeMorse

open OMA.MaxwellWeakProbe.Aux OMA.MaxwellWeakProbe Filter Set
open scoped Topology BigOperators

private theorem invertible_of_injective (A : E →L[ℝ] E) (hA : Function.Injective A) :
    A.IsInvertible := by
  have hs := (LinearMap.injective_iff_surjective (f := A.toLinearMap)).mp hA
  exact ⟨ContinuousLinearEquiv.ofBijective A (LinearMap.ker_eq_bot.mpr hA)
    (LinearMap.range_eq_top.mpr hs), rfl⟩

/-- The scaled derivative of a single moving probe plus a bounded limiting
background derivative converges to the derivative of the Coulomb kernel. -/
theorem scaled_probe_with_background (b : E) (v : ℝ → E) (G : ℝ → E → E)
    (hv : v 0 ≠ 0) (hc : ContinuousAt v 0)
    (hG : ∀ᶠ δ in 𝓝[>] (0 : ℝ), DifferentiableAt ℝ (G δ) b)
    (A : E →L[ℝ] E)
    (hA : Tendsto (fun δ => fderiv ℝ (G δ) b) (𝓝[>] (0 : ℝ)) (𝓝 A)) :
    let F := fun δ x => δ ^ 2 • coulomb (x - (b + δ • v δ)) + G δ x
    Tendsto (fun δ => δ • fderiv ℝ (F δ) b) (𝓝[>] (0 : ℝ))
      (𝓝 (fderiv ℝ coulomb (-v 0))) ∧
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), (fderiv ℝ (F δ) b).IsInvertible := by
  let l := 𝓝[>] (0 : ℝ)
  let F := fun δ x => δ ^ 2 • coulomb (x - (b + δ • v δ)) + G δ x
  have hvnear : ∀ᶠ δ in l, v δ ≠ 0 :=
    hc.tendsto.mono_left nhdsWithin_le_nhds |>.eventually
      (isOpen_compl_singleton.mem_nhds hv)
  have hpos : ∀ᶠ δ in l, 0 < δ := self_mem_nhdsWithin
  have hvneg : Tendsto (fun δ => -v δ) l (𝓝 (-v 0)) :=
    hc.neg.tendsto.mono_left nhdsWithin_le_nhds
  have hDK : Tendsto (fun δ => fderiv ℝ coulomb (-v δ)) l
      (𝓝 (fderiv ℝ coulomb (-v 0))) :=
    ((coulomb_smooth (neg_ne_zero.mpr hv)).fderiv_right (m := 0)
      (by norm_num)).continuousAt.tendsto.comp hvneg
  have hδ : Tendsto (fun δ : ℝ => δ) l (𝓝 0) := nhdsWithin_le_nhds
  have hlim : Tendsto (fun δ => δ • fderiv ℝ (F δ) b) l
      (𝓝 (fderiv ℝ coulomb (-v 0))) := by
    have ht : Tendsto (fun δ => fderiv ℝ coulomb (-v δ) +
        δ • fderiv ℝ (G δ) b) l (𝓝 (fderiv ℝ coulomb (-v 0) + (0 : ℝ) • A)) :=
      hDK.add (hδ.smul hA)
    rw [show (0 : ℝ) • A = 0 from zero_smul ℝ A, add_zero] at ht
    apply ht.congr'
    filter_upwards [hvnear, hpos, hG] with δ hvδ hδ₀ hg
    let c := b + δ • v δ
    have hcoord : c + δ • (-v δ) = b := by simp [c, smul_neg]
    have hprobe := probe_derivative δ hδ₀ c (-v δ) (neg_ne_zero.mpr hvδ)
    rw [hcoord] at hprobe
    have hdif : DifferentiableAt ℝ (fun x : E => δ ^ 2 • coulomb (x-c)) b := by
      have haway : b - c ≠ 0 := by
        dsimp [c]
        rw [show b - (b + δ • v δ) = -(δ • v δ) by abel]
        exact neg_ne_zero.mpr (smul_ne_zero hδ₀.ne' hvδ)
      exact (((coulomb_smooth haway).differentiableAt one_ne_zero).comp b
        ((differentiableAt_id (𝕜 := ℝ)).sub_const c)).const_smul (δ ^ 2)
    change _ = δ • fderiv ℝ (fun x : E => δ ^ 2 • coulomb (x-c) + G δ x) b
    rw [fderiv_fun_add hdif hg, hprobe, smul_add, smul_smul,
      mul_inv_cancel₀ hδ₀.ne', one_smul]
  have hi : Function.Injective (fderiv ℝ coulomb (-v 0)) := by
    intro x y h
    have h' := congrArg (fun w => fderiv ℝ undo (coulomb (-v 0)) w) h
    change ((fderiv ℝ undo (coulomb (-v 0))).comp (fderiv ℝ coulomb (-v 0))) x =
      ((fderiv ℝ undo (coulomb (-v 0))).comp (fderiv ℝ coulomb (-v 0))) y at h'
    rw [kernel_derivative_left_inverse (neg_ne_zero.mpr hv)] at h'
    exact h'
  refine ⟨hlim, ?_⟩
  filter_upwards [hlim (ContinuousLinearMap.isOpen_injective.mem_nhds hi)] with δ hδ₀
  exact invertible_of_injective _ (fun x y h => hδ₀ (congrArg (fun z : E => δ • z) h))


private theorem charge_hasFDerivAt (q : ℝ) (a b : E) (h : b ≠ a) :
    HasFDerivAt (fun x : E => q • coulomb (x - a))
      (q • fderiv ℝ coulomb (b - a)) b := by
  have hsub := (hasFDerivAt_id (𝕜 := ℝ) b).sub_const a
  have hd := ((coulomb_smooth (sub_ne_zero.mpr h)).differentiableAt one_ne_zero).hasFDerivAt
  have hh := (hd.comp b hsub).const_smul q
  change HasFDerivAt (fun x : E => q • coulomb (x-a)) _ b at hh
  simpa only [ContinuousLinearMap.comp_id] using hh

/-- Simultaneous weak probes have the same single-probe limit at every
distinct anchor. The hypotheses concern the sites and the displacement
branch; the derivative statement does not require the force equations. -/
theorem weak_probe_derivative {ι κ : Type*} [Fintype ι] [Fintype κ]
    (q : ι → ℝ) (a : ι → E) (b : κ → E) (v : ℝ → κ → E)
    (hb : Function.Injective b) (ha : ∀ j i, b j ≠ a i)
    (hv : ∀ j, v 0 j ≠ 0) (hc : ∀ j, ContinuousAt (fun δ => v δ j) 0) :
    let F := fun (δ : ℝ) (x : E) => (∑ i, q i • coulomb (x - a i)) +
      ∑ k, δ ^ 2 • coulomb (x - (b k + δ • v δ k))
    ∀ j,
      Tendsto (fun δ => δ • fderiv ℝ (F δ) (b j)) (𝓝[>] (0 : ℝ))
        (𝓝 (fderiv ℝ coulomb (-v 0 j))) ∧
      ∀ᶠ δ in 𝓝[>] (0 : ℝ), (fderiv ℝ (F δ) (b j)).IsInvertible := by
  classical
  intro F j
  let l := 𝓝[>] (0 : ℝ)
  let c := fun (δ : ℝ) k => b k + δ • v δ k
  let G := fun δ (x : E) => (∑ i, q i • coulomb (x - a i)) +
    ∑ k ∈ Finset.univ.erase j, δ ^ 2 • coulomb (x - c δ k)
  let A := ∑ i, q i • fderiv ℝ coulomb (b j - a i)
  have hm (k : κ) : Tendsto (fun δ => b j - c δ k) l (𝓝 (b j - b k)) := by
    have hδ : Tendsto (fun δ : ℝ => δ) l (𝓝 0) := nhdsWithin_le_nhds
    have hcv := (hc k).tendsto.mono_left (show l ≤ 𝓝 (0 : ℝ) from nhdsWithin_le_nhds)
    simpa only [c, zero_smul, add_zero] using
      (tendsto_const_nhds.sub (tendsto_const_nhds.add (hδ.smul hcv)))
  have hsite : ∀ᶠ δ in l, ∀ k ∈ Finset.univ.erase j, b j ≠ c δ k := by
    apply eventually_all.mpr
    intro k
    by_cases hk : k ∈ Finset.univ.erase j
    · have hb' : b j - b k ≠ 0 :=
        sub_ne_zero.mpr (fun he => (Finset.mem_erase.mp hk).1 (hb he).symm)
      filter_upwards [hm k (isOpen_compl_singleton.mem_nhds hb')] with δ hδ _
      exact sub_ne_zero.mp hδ
    · exact Eventually.of_forall fun _ h => (hk h).elim
  have hG : ∀ᶠ δ in l, HasFDerivAt (G δ)
      (A + ∑ k ∈ Finset.univ.erase j, δ ^ 2 • fderiv ℝ coulomb (b j - c δ k)) (b j) := by
    filter_upwards [hsite] with δ hδ
    exact (HasFDerivAt.fun_sum (u := Finset.univ) fun i _ =>
      charge_hasFDerivAt (q i) (a i) (b j) (ha j i)).fun_add
      (HasFDerivAt.fun_sum fun k hk => charge_hasFDerivAt (δ ^ 2) (c δ k) (b j) (hδ k hk))
  have hD : Tendsto (fun δ => fderiv ℝ (G δ) (b j)) l (𝓝 A) := by
    have ht (k : κ) (hk : k ∈ Finset.univ.erase j) :
        Tendsto (fun δ => δ ^ 2 • fderiv ℝ coulomb (b j - c δ k)) l (𝓝 (0 : E →L[ℝ] E)) := by
      have hne : b j - b k ≠ 0 :=
        sub_ne_zero.mpr (fun he => (Finset.mem_erase.mp hk).1 (hb he).symm)
      have hK := ((coulomb_smooth hne).fderiv_right (m := 0)
        (by norm_num)).continuousAt.tendsto.comp (hm k)
      have hδ : Tendsto (fun δ : ℝ => δ) l (𝓝 0) := nhdsWithin_le_nhds
      simpa only [Function.comp_apply, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_smul] using (hδ.pow 2).smul hK
    have hsum := tendsto_finsetSum (Finset.univ.erase j) ht
    have hlim := (tendsto_const_nhds (x := A)).add hsum
    simp only [Finset.sum_const_zero, add_zero] at hlim
    apply hlim.congr'
    filter_upwards [hG] with δ hδ
    exact hδ.fderiv.symm
  have hmain := scaled_probe_with_background (b j) (fun δ => v δ j) G
    (hv j) (hc j) (hG.mono fun _ h => h.differentiableAt) A hD
  have he : (fun δ x => δ ^ 2 • coulomb (x - (b j + δ • v δ j)) + G δ x) = F := by
    funext δ x
    have hadd := Finset.sum_erase_add
      (s := (Finset.univ : Finset κ)) (f := fun k => δ ^ 2 • coulomb (x - c δ k))
      (Finset.mem_univ j)
    change δ ^ 2 • coulomb (x - c δ j) + _ = (∑ i, q i • coulomb (x - a i)) +
      ∑ k, δ ^ 2 • coulomb (x - c δ k)
    rw [← hadd]
    dsimp only [G]
    abel
  rw [← he]
  exact hmain

end OMA.MaxwellProbeMorse

/-! Persistence of an original Morse sample after adding weak moving probes. -/

namespace OMA.MaxwellPlantSample

open OMA.MaxwellWeakProbe.Aux OMA.MaxwellProbeImplicit
open Arxiv.«2607.27197» Filter InnerProductSpace
open scoped Topology BigOperators Gradient RealInnerProductSpace

private abbrev Dual := E →L[ℝ] ℝ

private lemma grad_zero {V : E → ℝ} {x} :
    ∇ V x = 0 ↔ fderiv ℝ V x = 0 := by
  rw [← toDual_gradient]
  exact (toDual ℝ _).map_eq_zero_iff.symm

private lemma hessian_iff (V : E → ℝ) (x : E) :
    HasNondegenerateHessianAt V x ↔ (fderiv ℝ (fderiv ℝ V) x).IsInvertible := by
  let L := fderiv ℝ (fderiv ℝ V) x
  change (∀ v : E, v ≠ 0 → ∃ w, iteratedFDeriv ℝ 2 V x ![v,w] ≠ 0) ↔ L.IsInvertible
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  change (∀ v : E, v ≠ 0 → ∃ w, L v w ≠ 0) ↔ L.IsInvertible
  constructor
  · intro h
    have hk : L.ker = ⊥ := by
      apply LinearMap.ker_eq_bot'.mpr
      intro v hv
      by_contra hn
      obtain ⟨w, hw⟩ := h v hn
      change L v = 0 at hv
      exact hw (by rw [hv]; rfl)
    have hdim : Module.finrank ℝ E = Module.finrank ℝ Dual :=
      (toDual ℝ E).toLinearEquiv.finrank_eq
    have hr : L.range = ⊤ := LinearMap.range_eq_top.mpr
      ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp (LinearMap.ker_eq_bot.mp hk))
    exact ⟨ContinuousLinearEquiv.ofBijective L hk hr, rfl⟩
  · rintro ⟨A,hA⟩ v hv
    by_contra! h
    apply hv
    apply A.injective
    rw [map_zero]
    change (A : E →L[ℝ] Dual) v = 0
    rw [hA]
    ext w
    exact h w
private lemma dist_derivative (a x : E) (h : x ≠ a) :
    HasFDerivAt (fun y => dist y a) ((dist x a)⁻¹ • innerSL ℝ (x-a)) x := by
  have hn := norm_ne_zero_iff.mpr (sub_ne_zero.mpr h)
  have hs : HasFDerivAt (fun y : E => ‖y-a‖^2) (2 • innerSL ℝ (x-a)) x := by
    simpa using ((hasFDerivAt_id x).sub_const a).norm_sq
  convert! hs.sqrt (pow_ne_zero 2 hn) using 1
  · funext y
    simp [dist_eq_norm, Real.sqrt_sq (norm_nonneg _)]
  · simp only [dist_eq_norm, Real.sqrt_sq (norm_nonneg _), ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    congr 1
    field_simp
    norm_num

private noncomputable def dCharge (q : ℝ) (a x : E) : E →L[ℝ] ℝ :=
  (-q / dist x a ^ 3) • innerSL ℝ (x-a)

private lemma charge_derivative (q : ℝ) (a x : E) (h : x ≠ a) :
    HasFDerivAt (fun y => q / dist y a) (dCharge q a x) x := by
  have hn : dist x a ≠ 0 := dist_ne_zero.mpr h
  have hd := dist_derivative a x h
  convert! ((hasDerivAt_inv hn).comp_hasFDerivAt x hd).const_mul q using 1
  dsimp [dCharge]
  rw [smul_smul, smul_smul]
  congr 1
  field_simp
private lemma potential_derivative {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E) (x : E)
    (hx : ∀ j, x ≠ a j) :
    fderiv ℝ (potential q a) x = ∑ j, dCharge (q j) (a j) x := by
  exact (HasFDerivAt.fun_sum (u := Finset.univ)
    (fun j _ => charge_derivative (q j) (a j) x (hx j))).fderiv

private noncomputable def force {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E) (x : E) :=
  ∑ j, q j • coulomb (x - a j)

private lemma force_smooth {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E) {x : E}
    (hx : ∀ j, x ≠ a j) : ContDiffAt ℝ 1 (force q a) x := by
  unfold force
  apply ContDiffAt.sum
  intro j _
  have hs : ContDiffAt ℝ 1 (fun y : E => y - a j) x := contDiffAt_id.sub contDiffAt_const
  have hk := (coulomb_smooth (sub_ne_zero.mpr (hx j))).comp x hs
  exact (contDiffAt_const (c := q j)).smul hk

private lemma deriv_force {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E) {x : E}
    (hx : ∀ j, x ≠ a j) :
    fderiv ℝ (potential q a) x = (innerSL ℝ) (-force q a x) := by
  rw [potential_derivative _ _ _ hx, force, map_neg, map_sum, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  simp [dCharge, coulomb, map_smul, smul_smul, dist_eq_norm, div_eq_mul_inv]

private lemma mem_eq {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E) (x : E) :
    x ∈ equilibria q a ↔ (∀ j, x ≠ a j) ∧ force q a x = 0 := by
  change (x ∉ Set.range a ∧ _) ↔ _
  have haway : x ∉ Set.range a ↔ ∀ j, x ≠ a j := by simp [eq_comm]
  rw [haway]
  apply and_congr_right
  intro hx
  rw [grad_zero, deriv_force q a hx]
  change (toDual ℝ E) (-force q a x) = 0 ↔ _
  simp

private lemma hessian_iff_inj {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E) {x : E}
    (hx : ∀ j, x ≠ a j) :
    HasNondegenerateHessianAt (potential q a) x ↔ Function.Injective (fderiv ℝ (force q a) x) := by
  have hh : fderiv ℝ (potential q a) =ᶠ[𝓝 x] fun y => innerSL ℝ (-force q a y) := by
    filter_upwards [eventually_all.mpr (fun j => isOpen_compl_singleton.mem_nhds (hx j))] with y hy
    exact deriv_force q a hy
  have hd := (innerSL ℝ (E := E)).hasFDerivAt.comp x
    ((force_smooth q a hx).differentiableAt one_ne_zero).hasFDerivAt.neg
  rw [hessian_iff, hh.fderiv_eq]
  change (fderiv ℝ (innerSL ℝ (E := E) ∘ (-force q a)) x).IsInvertible ↔ _
  rw [hd.fderiv]
  let L := fderiv ℝ (force q a) x
  constructor
  · rintro ⟨A, hA⟩ v w h
    apply A.injective
    change (A : E →L[ℝ] (E →L[ℝ] ℝ)) v = (A : E →L[ℝ] (E →L[ℝ] ℝ)) w
    rw [hA]
    simp only [ContinuousLinearMap.comp_apply, neg_apply, h]
  · intro h
    have hsur := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := L.toLinearMap) rfl).mp h
    let B := ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.mpr h)
      (LinearMap.range_eq_top.mpr hsur)
    refine ⟨(B.trans (ContinuousLinearEquiv.neg ℝ)).trans (toDual ℝ E).toContinuousLinearEquiv, ?_⟩
    rfl

/-- The catalog equilibrium equation is the pole-free outward force equation. -/
theorem mem_equilibria_iff_force {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E) (x : E) :
    x ∈ equilibria q a ↔ (∀ j, x ≠ a j) ∧ (∑ j, q j • coulomb (x - a j)) = 0 :=
  mem_eq q a x

private lemma force_scale {n : ℕ} (r : ℝ) (q : Fin n → ℝ) (a : Fin n → E) (x : E) :
    force (fun j => r * q j) a x = r • force q a x := by
  simp only [force, Finset.smul_sum, mul_smul]

private lemma equilibria_scale {n : ℕ} (r : ℝ) (hr : r ≠ 0) (q : Fin n → ℝ) (a : Fin n → E) :
    equilibria (fun j => r * q j) a = equilibria q a := by
  ext x
  rw [mem_eq, mem_eq, force_scale]
  simp [hr]

private lemma hessian_scale_iff {n : ℕ} (r : ℝ) (hr : r ≠ 0) (q : Fin n → ℝ)
    (a : Fin n → E) {x : E} (hx : ∀ j, x ≠ a j) :
    HasNondegenerateHessianAt (potential (fun j => r * q j) a) x ↔
      HasNondegenerateHessianAt (potential q a) x := by
  rw [hessian_iff_inj _ _ hx, hessian_iff_inj _ _ hx]
  have hfun : force (fun j => r * q j) a = r • force q a :=
    funext (force_scale r q a)
  rw [hfun, (((force_smooth q a hx).differentiableAt one_ne_zero).hasFDerivAt.const_smul r).fderiv]
  constructor
  · intro h y z he
    apply h
    change r • (fderiv ℝ (force q a) x) y = r • (fderiv ℝ (force q a) x) z
    rw [he]
  · intro h y z he
    apply h
    change r • (fderiv ℝ (force q a) x) y = r • (fderiv ℝ (force q a) x) z at he
    exact (smul_right_injective E hr) he

/-- Multiplying all charge strengths by the same nonzero scalar preserves
the catalog Morse equilibrium set. -/
theorem nondegenerate_scale {n : ℕ} (r : ℝ) (hr : r ≠ 0)
    (q : Fin n → ℝ) (a : Fin n → E) :
    nondegenerateEquilibria (fun j => r * q j) a = nondegenerateEquilibria q a := by
  ext x
  change (_ ∧ _) ↔ (_ ∧ _)
  rw [equilibria_scale r hr]
  exact and_congr_right fun hx => hessian_scale_iff r hr q a ((mem_eq q a x).mp hx).1

/-- A zero of the outward Coulomb field with invertible derivative,
away from all charge sites, is a catalog Morse equilibrium. -/
theorem mem_nondegenerate_of_force {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E) (x : E)
    (haway : ∀ j, x ≠ a j)
    (hz : (∑ j, q j • coulomb (x - a j)) = 0)
    (hinv : (fderiv ℝ (fun y => ∑ j, q j • coulomb (y - a j)) x).IsInvertible) :
    x ∈ nondegenerateEquilibria q a := by
  refine ⟨(mem_eq q a x).mpr ⟨haway, hz⟩, (hessian_iff_inj q a haway).mpr ?_⟩
  obtain ⟨L, hL⟩ := hinv
  change Function.Injective (fderiv ℝ (fun y => ∑ j, q j • coulomb (y - a j)) x)
  rw [← hL]
  exact L.injective

/-- A finite sample avoiding the original sites and fixed probe anchors
continues to distinct physical Morse equilibria under weak probes. -/
theorem persistent_physical_sample {ι : Type*} [Fintype ι] {n m : ℕ}
    (q : Fin n → ℝ) (a : Fin n → E) (b : Fin m → E) (v : ℝ → Fin m → E)
    (hv : ContDiffAt ℝ 1 v 0) (x₀ : ι → E) (hi : Function.Injective x₀)
    (hx : ∀ i, x₀ i ∈ nondegenerateEquilibria q a)
    (hb : ∀ i j, x₀ i ≠ b j) :
    let Q := fun δ : ℝ => Fin.addCases q (fun _ : Fin m => δ ^ 2)
    let A := fun δ : ℝ => Fin.addCases a (fun j : Fin m => b j + δ • v δ j)
    ∃ x : ι → ℝ → E, (∀ i, x i 0 = x₀ i ∧ ContDiffAt ℝ 1 (x i) 0) ∧
      ∀ᶠ δ in 𝓝 (0 : ℝ), Function.Injective (fun i => x i δ) ∧
        (∀ i j, x i δ ≠ b j) ∧
        ∀ i, x i δ ∈ nondegenerateEquilibria (Q δ) (A δ) := by
  classical
  intro Q A
  let G : ℝ × E → E := fun z => ∑ j, Q z.1 j • coulomb (z.2 - A z.1 j)
  have hQ (j : Fin (n + m)) : ContDiffAt ℝ 1 (fun δ => Q δ j) 0 := by
    refine Fin.addCases ?_ ?_ j
    · intro i
      simpa [Q] using (contDiffAt_const : ContDiffAt ℝ 1 (fun _ : ℝ => q i) 0)
    · intro i
      simpa [Q] using (contDiffAt_id.pow 2 :
        ContDiffAt ℝ 1 (fun δ : ℝ => δ ^ 2) 0)
  have hA (j : Fin (n + m)) : ContDiffAt ℝ 1 (fun δ => A δ j) 0 := by
    refine Fin.addCases ?_ ?_ j
    · intro i
      simpa [A] using (contDiffAt_const : ContDiffAt ℝ 1 (fun _ : ℝ => a i) 0)
    · intro i
      have hvi : ContDiffAt ℝ 1 (fun δ => v δ i) 0 := (contDiffAt_pi.mp hv) i
      simpa [A] using (contDiffAt_const (c := b i)).add (contDiffAt_id.smul hvi)
  have hbase (i : ι) := (mem_eq q a (x₀ i)).mp (hx i).1
  have haway (i : ι) (j : Fin (n + m)) : x₀ i ≠ A 0 j := by
    refine Fin.addCases ?_ ?_ j
    · intro k
      simpa [A] using (hbase i).1 k
    · intro k
      simpa [A] using hb i k
  have hG (i : ι) : ContDiffAt ℝ 1 G (0, x₀ i) := by
    unfold G
    apply ContDiffAt.sum
    intro j _
    have haComp : ContDiffAt ℝ 1 (fun z : ℝ × E => A z.1 j) (0, x₀ i) :=
      ContDiffAt.comp (g := fun δ : ℝ => A δ j) (f := Prod.fst)
        (0, x₀ i) (hA j) contDiffAt_fst
    have hqComp : ContDiffAt ℝ 1 (fun z : ℝ × E => Q z.1 j) (0, x₀ i) :=
      ContDiffAt.comp (g := fun δ : ℝ => Q δ j) (f := Prod.fst)
        (0, x₀ i) (hQ j) contDiffAt_fst
    have hsub : ContDiffAt ℝ 1 (fun z : ℝ × E => z.2 - A z.1 j) (0, x₀ i) :=
      contDiffAt_snd.sub haComp
    have hk : ContDiffAt ℝ 1 (fun z : ℝ × E => coulomb (z.2 - A z.1 j)) (0, x₀ i) :=
      ContDiffAt.comp (g := coulomb) (f := fun z : ℝ × E => z.2 - A z.1 j)
        (0, x₀ i) (coulomb_smooth (sub_ne_zero.mpr (haway i j))) hsub
    exact hqComp.smul hk
  have hphysical (δ : ℝ) : (fun y => G (δ, y)) =
      force (Q δ) (A δ) := rfl
  have hzero : (fun y => G (0, y)) = force q a := by
    funext y
    change (∑ j, Q 0 j • coulomb (y - A 0 j)) = force q a y
    rw [Fin.sum_univ_add]
    simp [Q, A, force]
  have hinv (i : ι) : (fderiv ℝ (fun y => G (0, y)) (x₀ i)).IsInvertible := by
    rw [hzero]
    let L := fderiv ℝ (force q a) (x₀ i)
    have hj : Function.Injective L :=
      (hessian_iff_inj q a (hbase i).1).mp (hx i).2
    have hsurj := (LinearMap.injective_iff_surjective (f := L.toLinearMap)).mp hj
    exact ⟨ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.mpr hj)
      (LinearMap.range_eq_top.mpr hsurj), rfl⟩
  have hz (i : ι) : G (0, x₀ i) = 0 :=
    (congrFun hzero (x₀ i)).trans (hbase i).2
  obtain ⟨x, hinit, hnear⟩ := persistent_sample G 0 x₀ A hi
    (fun j => (hA j).continuousAt) haway hG hz hinv
  have hanchors : ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ i j, x i δ ≠ b j := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro j
    have ht : Tendsto (x i) (𝓝 (0 : ℝ)) (𝓝 (x₀ i)) := by
      rw [← (hinit i).1]
      exact (hinit i).2.continuousAt
    exact ht (isOpen_compl_singleton.mem_nhds (hb i j))
  refine ⟨x, hinit, (hnear.and hanchors).mono ?_⟩
  rintro δ ⟨⟨hinj, hsafe, hfield⟩, hfixed⟩
  refine ⟨hinj, hfixed, fun i => mem_nondegenerate_of_force (Q δ) (A δ) (x i δ)
    (hsafe i) ?_ ?_⟩
  · exact (congrFun (hphysical δ).symm (x i δ)).trans (hfield i).1
  · rw [← show (fun y => G (δ, y)) =
        (fun y => ∑ j, Q δ j • coulomb (y - A δ j)) from hphysical δ]
    exact (hfield i).2

/-- Distinct planted anchors add their full cardinality to a continued
finite sample that initially avoids them. -/
theorem persistent_sample_with_anchors {n m : ℕ}
    (q : Fin n → ℝ) (a : Fin n → E) (b : Fin m → E) (v : ℝ → Fin m → E)
    (hv : ContDiffAt ℝ 1 v 0) (T : Finset E)
    (hT : ∀ x ∈ T, x ∈ nondegenerateEquilibria q a)
    (hbi : Function.Injective b) (hb : ∀ x ∈ T, ∀ j, x ≠ b j) :
    let Q := fun δ : ℝ => Fin.addCases q (fun _ : Fin m => δ ^ 2)
    let A := fun δ : ℝ => Fin.addCases a (fun j : Fin m => b j + δ • v δ j)
    (∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ j, b j ∈ nondegenerateEquilibria (Q δ) (A δ)) →
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∃ S : Finset E, T.card + m = S.card ∧
      (∀ y ∈ S, y ∈ nondegenerateEquilibria (Q δ) (A δ)) ∧ ∀ j, b j ∈ S := by
  classical
  intro Q A hplanted
  obtain ⟨x, _, hnear⟩ := persistent_physical_sample q a b v hv
    (fun i : T => (i : E)) Subtype.val_injective
    (fun i => hT i i.property) (fun i => hb i i.property)
  filter_upwards [hnear.filter_mono nhdsWithin_le_nhds, hplanted] with δ hx hp
  rcases hx with ⟨hi, hd, hm⟩
  let f : T ⊕ Fin m → E := Sum.elim (fun i => x i δ) b
  have hf : Function.Injective f := by
    rintro (i | j) (i' | j') hh
    · exact congrArg Sum.inl (hi hh)
    · exact (hd i j' hh).elim
    · exact (hd i' j hh.symm).elim
    · exact congrArg Sum.inr (hbi hh)
  let e : T ⊕ Fin m ↪ E := ⟨f, hf⟩
  refine ⟨Finset.univ.map e, ?_, ?_, ?_⟩
  · simp
  · intro y hy
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hy
    rcases i with i | j
    · exact hm i
    · exact hp j
  · intro j
    exact Finset.mem_map.mpr ⟨Sum.inr j, Finset.mem_univ _, rfl⟩

end OMA.MaxwellPlantSample

/-! Simultaneous planted anchors are physical Morse zeros off all sites. -/

namespace OMA.MaxwellPlantedAnchors
open OMA.MaxwellWeakProbe.Aux OMA.MaxwellPlantProbes Filter
open scoped Topology BigOperators

/-- Positive weak probes can be placed near any distinct regular anchor set
with nonzero background field. All anchors become nondegenerate zeros, and
the old and new sites remain distinct. -/
theorem planted_anchors {n m : ℕ} (q : Fin n → ℝ) (a : Fin n → E) (b : Fin m → E)
    (ha : Function.Injective a) (hb : Function.Injective b) (hab : ∀ j i, b j ≠ a i)
    (hf : ∀ j, (∑ i, q i • coulomb (b j - a i)) ≠ 0) :
    ∃ v : ℝ → Fin m → E,
      (∀ j, v 0 j = undo (∑ i, q i • coulomb (b j - a i))) ∧
      ContDiffAt ℝ 1 v 0 ∧
      ∀ᶠ δ in 𝓝[>] (0 : ℝ),
        let sites := Fin.addCases a (fun j => b j + δ • v δ j)
        let F := fun x : E => (∑ i, q i • coulomb (x-a i)) +
          ∑ k, δ^2 • coulomb (x - (b k + δ • v δ k))
        Function.Injective sites ∧ (∀ j k, b j ≠ sites k) ∧
        ∀ j, F (b j) = 0 ∧ (fderiv ℝ F (b j)).IsInvertible := by
  let f (j : Fin m) := ∑ i, q i • coulomb (b j - a i)
  obtain ⟨v,hv,hcont,hforce⟩ := plant_physical b f hb hf
  have hc (j : Fin m) : ContinuousAt (fun δ => v δ j) 0 :=
    (continuous_apply j).continuousAt.comp hcont.continuousAt
  have hn (j : Fin m) : v 0 j ≠ 0 := by rw [hv j]; exact undo_ne_zero (hf j)
  have hsites := OMA.MaxwellProbeSites.distinct_probes a b v ha hb hab hc hn
  have hmorse : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ j,
      (fderiv ℝ (fun x : E => (∑ i, q i • coulomb (x-a i)) +
        ∑ k, δ^2 • coulomb (x - (b k + δ • v δ k))) (b j)).IsInvertible := by
    apply Filter.eventually_all.mpr
    intro j
    exact (OMA.MaxwellProbeMorse.weak_probe_derivative q a b v hb hab hn hc j).2
  refine ⟨v,hv,hcont,?_⟩
  filter_upwards [hsites, hmorse, hforce.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin]
    with δ hs hm he hp
  refine ⟨hs.1, hs.2, ?_⟩
  intro j
  exact ⟨he hp j, hm j⟩

end OMA.MaxwellPlantedAnchors

namespace OMA.P_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R9_H1_R1_H1_R1_H2

open Arxiv.«2607.27197» Filter
open OMA.MaxwellWeakProbe.Aux OMA.MaxwellProbeWeights OMA.MaxwellPlantSample
open scoped Topology

theorem main : OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R9_H1_R1_H1_R1.H2 := by
  unfold OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R9_H1_R1_H1_R1.H2
  dsimp only
  intro n hn q a ha hq T hT hmeas
  let m := n / 2
  let b (j : Fin m) : E := EuclideanSpace.single 0 ((j.val : ℝ) + 1)
  have hb : Function.Injective b := by
    intro i j h
    have h0 := congrArg (fun x : E => x 0) h
    simp [b] at h0
    exact Fin.ext (by exact_mod_cast h0)
  obtain ⟨hab, hTb, hf, hdir⟩ := hmeas
  let L (j : Fin m) := measure a (b j)
  have hne (j : Fin m) : L j q ≠ 0 := by simpa only [L, b, m, measure_apply, coulomb] using hf j
  have hspan (w : Fin n → ℝ) (hw : ∀ j, ∃ t : ℝ, L j w = t • L j q) :
      ∃ t : ℝ, w = t • q := hdir w (by simpa only [L, b, m, measure_apply, coulomb] using hw)
  obtain ⟨v, _, hv, hp⟩ := OMA.MaxwellPlantedAnchors.planted_anchors q a b ha hb hab
    (fun j => by simpa only [L, measure_apply] using hne j)
  let c (δ : ℝ) (j : Fin m) := b j + δ • v δ j
  let A (δ : ℝ) (k : Fin (n+m)) : E := Fin.addCases a (c δ) k
  let Q (δ : ℝ) (k : Fin (n+m)) : ℝ := Fin.addCases q (fun _ : Fin m => δ ^ 2) k
  have hsum (δ : ℝ) (x : E) : (∑ k, Q δ k • coulomb (x - A δ k)) =
      (∑ i, q i • coulomb (x - a i)) + ∑ j, δ ^ 2 • coulomb (x - c δ j) := by
    rw [Fin.sum_univ_add]
    simp [A, Q]
  have hanch : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ j, b j ∈ nondegenerateEquilibria (Q δ) (A δ) := by
    filter_upwards [hp] with δ hx j
    apply mem_nondegenerate_of_force (Q δ) (A δ) (b j) (hx.2.1 j)
    · rw [hsum]; exact (hx.2.2 j).1
    · simp_rw [hsum]
      exact (hx.2.2 j).2
  have sample := persistent_sample_with_anchors q a b v hv T hT hb hTb hanch
  have hc (j : Fin m) : Tendsto (fun δ => c δ j) (𝓝 0) (𝓝 (b j)) := by
    have hcv := ((continuous_apply j).continuousAt.comp hv.continuousAt).tendsto
    have hi : Tendsto (fun δ : ℝ => δ) (𝓝 0) (𝓝 0) := tendsto_id
    simpa [c] using (tendsto_const_nhds (x := b j)).add (hi.smul hcv)
  let i : Fin n := ⟨0, hn⟩
  have rank := OMA.MaxwellProbeRigidity.planted_strengths L q hne hspan
    (normalize (m := m) q i) (normalize_apply q i (hq i)) b hb c hc
    (hp.mono fun δ hx j => by simpa only [L, measure_apply, coulomb, c] using (hx.2.2 j).1)
  have hpos : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ := self_mem_nhdsWithin
  obtain ⟨δ, hx, hreg, hS, hker, hd⟩ := (hp.and (hanch.and (sample.and (rank.and hpos)))).exists
  obtain ⟨S, hcard, hsamp, _⟩ := hS
  let τ := δ ^ 2
  have ht : τ ≠ 0 := pow_ne_zero _ hd.ne'
  let p (k : Fin (n+m)) : ℝ := Fin.addCases (fun i => q i / τ) (fun _ : Fin m => (1 : ℝ)) k
  have hnrm : (fun k => τ⁻¹ * Q δ k) = p := by
    funext k
    refine Fin.addCases (fun i => ?_) (fun j => ?_) k
    · simp [p, Q, div_eq_inv_mul]
    · simp [p, Q, τ, hd.ne']
  have hscale : nondegenerateEquilibria p (A δ) = nondegenerateEquilibria (Q δ) (A δ) := by
    rw [← hnrm]
    exact nondegenerate_scale _ (inv_ne_zero ht) _ _
  refine ⟨p, A δ, S, hx.1, ?_, ?_, ?_, ?_, ?_, hcard.le⟩
  · intro k
    refine Fin.addCases (fun i => ?_) (fun j => ?_) k
    · change p (Fin.castAdd m i) ≠ 0
      simpa only [p, Fin.addCases_left] using div_ne_zero (hq i) ht
    · simp [p]
  · intro j; simp [p]
  · intro j; rw [hscale]; exact hreg j
  · intro u
    have hh := normalize_physical_kernel a (c δ) b q τ ht hker u
    refine Iff.trans ?_ hh
    constructor
    · intro h j
      exact ((mem_equilibria_iff_force u (A δ) (b j)).mp (h j)).2
    · intro h j
      exact (mem_equilibria_iff_force u (A δ) (b j)).mpr ⟨hx.2.1 j, h j⟩
  · intro x h; rw [hscale]; exact hsamp x h

end OMA.P_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R9_H1_R1_H1_R1_H2

theorem Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R9_H1_R1_H1_case2Proof : OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R9_H1_R1_H1_R1.H2 :=
  OMA.P_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R9_H1_R1_H1_R1_H2.main

end OMACombCase2


theorem OMA.solution : OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R9_H1_R1.H1 :=
  OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R9_H1_R1_H1_R1.main OMACombCase1.Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R9_H1_R1_H1_case1Proof OMACombCase2.Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R9_H1_R1_H1_case2Proof
