import OMAStatements.S_mo_315224
import Mathlib

open Set

private def Liftable (f : C(Circle, Circle)) : Prop :=
  ∃ φ : C(Circle, ℝ), ∀ x, f x = Circle.exp (φ x)

private theorem exp_pi_eq : Circle.exp Real.pi = -1 := by
  ext
  simp [Circle.coe_exp, Complex.exp_pi_mul_I]

private theorem liftable_mul {a b : C(Circle, Circle)} (ha : Liftable a) (hb : Liftable b) :
    Liftable (a * b) := by
  obtain ⟨φ, hφ⟩ := ha
  obtain ⟨ψ, hψ⟩ := hb
  refine ⟨φ + ψ, fun x => ?_⟩
  simp [hφ, hψ, Circle.exp_add]

private theorem liftable_inv {a : C(Circle, Circle)} (ha : Liftable a) : Liftable a⁻¹ := by
  obtain ⟨φ, hφ⟩ := ha
  refine ⟨-φ, fun x => ?_⟩
  simp [hφ, Circle.exp_neg]

private theorem liftable_of_ne {h : C(Circle, Circle)} (hh : ∀ x, h x ≠ -1) : Liftable h := by
  have hslit : ∀ x, ((h x : Circle) : ℂ) ∈ Complex.slitPlane := by
    intro x
    rw [Complex.mem_slitPlane_iff_arg]
    refine ⟨fun harg => hh x ?_, (h x).coe_ne_zero⟩
    rw [← Circle.exp_arg (h x), harg, exp_pi_eq]
  refine ⟨⟨fun x => Complex.arg ((h x : Circle) : ℂ), ?_⟩, fun x => (Circle.exp_arg (h x)).symm⟩
  rw [continuous_iff_continuousAt]
  intro x
  exact ContinuousAt.comp (f := fun y => ((h y : Circle) : ℂ)) (Complex.continuousAt_arg (hslit x))
    (continuous_subtype_val.comp h.continuous).continuousAt

private theorem nbhd_open (f : C(Circle, Circle)) :
    IsOpen {g : C(Circle, Circle) | ∀ x, (g * f⁻¹) x ≠ -1} := by
  have h1 : IsOpen {k : C(Circle, Circle) | MapsTo k univ ({-1}ᶜ : Set Circle)} :=
    ContinuousMap.isOpen_setOfPred_mapsTo isCompact_univ isOpen_compl_singleton
  have h2 : Continuous fun g : C(Circle, Circle) => g * f⁻¹ := continuous_mul_const _
  have := h1.preimage h2
  convert this using 1
  ext g
  simp [MapsTo]

private theorem key {f g : C(Circle, Circle)} (hg : ∀ x, (g * f⁻¹) x ≠ -1) :
    (Liftable f ↔ Liftable g) := by
  have hl := liftable_of_ne hg
  constructor
  · intro hf
    have := liftable_mul hl hf
    simpa using this
  · intro hgl
    have := liftable_mul (liftable_inv hl) hgl
    simpa using this

private theorem clopen : IsClopen {f : C(Circle, Circle) | Liftable f} := by
  constructor
  · rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
    intro f hf
    refine ⟨{g | ∀ x, (g * f⁻¹) x ≠ -1}, ?_, nbhd_open f, ?_⟩
    · intro g hg hgl
      exact hf ((key hg).mpr hgl)
    · intro x
      simp only [mul_inv_cancel, ContinuousMap.one_apply]
      intro h
      exact Circle.exp_pi_ne_one (by rw [exp_pi_eq]; exact h.symm)
  · rw [isOpen_iff_forall_mem_open]
    intro f hf
    refine ⟨{g | ∀ x, (g * f⁻¹) x ≠ -1}, ?_, nbhd_open f, ?_⟩
    · intro g hg
      exact (key hg).mp hf
    · intro x
      simp only [mul_inv_cancel, ContinuousMap.one_apply]
      intro h
      exact Circle.exp_pi_ne_one (by rw [exp_pi_eq]; exact h.symm)

private theorem not_liftable_id : ¬ Liftable (ContinuousMap.id Circle) := by
  rintro ⟨φ, hφ⟩
  let ψ : ℝ → ℝ := fun t => φ (Circle.exp t) - t
  have hψc : Continuous ψ := (φ.continuous.comp Circle.exp.continuous).sub continuous_id
  have hψ1 : ∀ t, Circle.exp (ψ t) = 1 := by
    intro t
    simp only [ψ, Circle.exp_sub, ← hφ]
    simp
  have h2pi : ψ (2 * Real.pi) = ψ 0 - 2 * Real.pi := by
    simp only [ψ, Circle.exp_two_pi, Circle.exp_zero, sub_zero]
  have hle : ψ (2 * Real.pi) ≤ ψ 0 - Real.pi := by rw [h2pi]; linarith [Real.pi_pos]
  have hle' : ψ 0 - Real.pi ≤ ψ 0 := by linarith [Real.pi_pos]
  obtain ⟨c, -, hc⟩ := intermediate_value_Icc' (by linarith [Real.pi_pos] : (0 : ℝ) ≤ 2 * Real.pi)
    hψc.continuousOn ⟨hle, hle'⟩
  have h3 := hψ1 c
  rw [hc, Circle.exp_sub, hψ1 0, exp_pi_eq] at h3
  have : (1 : Circle) / -1 = -1 := by
    ext
    simp
  rw [this] at h3
  exact Circle.exp_pi_ne_one (by rw [exp_pi_eq]; exact h3)

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_315224.main) := by
  intro h
  obtain ⟨t, ht⟩ := h 1 Circle
  have h1 : (1 : C(Circle, Circle)) ∈ connectedComponent t := by
    simpa using ht t⁻¹
  have h2 : ContinuousMap.id Circle ∈ connectedComponent t := by
    have := ht (t⁻¹ * ContinuousMap.id Circle)
    rwa [mul_comm, ← mul_assoc, mul_inv_cancel, one_mul] at this
  rw [connectedComponent_eq h1] at h2
  have hsub := clopen.connectedComponent_subset (x := 1) ⟨0, fun x => by simp⟩
  exact not_liftable_id (hsub h2)
