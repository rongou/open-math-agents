import OMAStatements.S_mo_287127
import Mathlib

/-!
The two copies of the point `1` (in the plane and in the sphere) are distinct points of the glued
space, since `1` is not in the open unit disc. Any neighbourhoods of them pull back to open sets of
`ℂ` containing `1`, whose intersection contains a real point `1 - δ` of the open disc; that point is
identified in both copies, so the neighbourhoods meet.
-/

theorem OMA.solution : type_of% @OMA.S_mo_287127.main := by
  intro hT2
  let π : ℂ ⊕ OnePoint ℂ → OMA.S_mo_287127.GluedLine := Quot.mk _
  have hπ : Continuous π := continuous_quot_mk
  let φ : ℂ ⊕ OnePoint ℂ → Prop := fun x => Sum.elim (fun z : ℂ => ‖z‖ < 1) (fun _ => True) x
  have hφ : ∀ a b, OMA.S_mo_287127.DiskIdentification a b → φ a = φ b := by
    intro a b h
    cases h with
    | identify z hz =>
      show (‖z‖ < 1) = True
      exact eq_true hz
  have hab : π (Sum.inl 1) ≠ π (Sum.inr ((1 : ℂ) : OnePoint ℂ)) := by
    intro h
    have h2 : (‖(1 : ℂ)‖ < 1) = True := congrArg (Quot.lift φ hφ) h
    have h3 := of_eq_true h2
    rw [norm_one] at h3
    exact lt_irrefl _ h3
  obtain ⟨U, V, hU, hV, haU, hbV, hUV⟩ := t2_separation hab
  let f : ℂ → OMA.S_mo_287127.GluedLine := fun z => π (Sum.inl z)
  let g : ℂ → OMA.S_mo_287127.GluedLine := fun z => π (Sum.inr (z : OnePoint ℂ))
  have hf : Continuous f := hπ.comp continuous_inl
  have hg : Continuous g := hπ.comp (continuous_inr.comp OnePoint.continuous_coe)
  have hO : IsOpen (f ⁻¹' U ∩ g ⁻¹' V) := (hU.preimage hf).inter (hV.preimage hg)
  have h1 : (1 : ℂ) ∈ f ⁻¹' U ∩ g ⁻¹' V := ⟨haU, hbV⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hO 1 h1
  have hm0 : 0 < min ε 1 := lt_min hε one_pos
  have hm1 : min ε 1 ≤ 1 := min_le_right _ _
  have hmε : min ε 1 ≤ ε := min_le_left _ _
  let δ : ℝ := min ε 1 / 2
  have hδ0 : 0 < δ := by
    show 0 < min ε 1 / 2
    linarith
  have hδ1 : δ < 1 := by
    show min ε 1 / 2 < 1
    linarith
  have hδε : δ < ε := by
    show min ε 1 / 2 < ε
    linarith
  let z : ℂ := ((1 - δ : ℝ) : ℂ)
  have hz : ‖z‖ < 1 := by
    show ‖((1 - δ : ℝ) : ℂ)‖ < 1
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
    linarith
  have hzb : z ∈ Metric.ball (1 : ℂ) ε := by
    rw [Metric.mem_ball, dist_eq_norm]
    have e : z - 1 = ((-δ : ℝ) : ℂ) := by
      show ((1 - δ : ℝ) : ℂ) - 1 = ((-δ : ℝ) : ℂ)
      push_cast
      ring
    rw [e, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos hδ0]
    exact hδε
  obtain ⟨hzU, hzV⟩ := hball hzb
  have heq : f z = g z := Quot.sound (OMA.S_mo_287127.DiskIdentification.identify z hz)
  have hzV' : f z ∈ V := by
    rw [heq]
    exact hzV
  exact Set.disjoint_left.1 hUV hzU hzV'
