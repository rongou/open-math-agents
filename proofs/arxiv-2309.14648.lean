import OMAStatements.S_arxiv_2309_14648
import Mathlib


open scoped Matrix in
theorem OMA.solution : type_of% @OMA.S_arxiv_2309_14648.main := by
  intro Ω k nz γ z
  classical
  have hz : @Measurable Ω (Fin nz → ℝ) (MeasurableSpace.comap z inferInstance) inferInstance z :=
    comap_measurable z
  have hv : @Measurable Ω (Fin (k + 1) → ℝ) (MeasurableSpace.comap z inferInstance) inferInstance
      (fun ω => γ *ᵥ z ω) :=
    (Continuous.measurable (Continuous.matrix_mulVec continuous_const continuous_id)).comp hz
  have hex : ∀ w : Fin (k + 1) → ℝ, ∃ n : ℕ, |w (Fin.ofNat (k + 1) n)| = ‖w‖ := by
    intro w
    obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun b => ‖w b‖₊)
    refine ⟨i.val, ?_⟩
    have hi' : Fin.ofNat (k + 1) i.val = i := by
      ext; simp [Fin.ofNat, Nat.mod_eq_of_lt i.isLt]
    rw [hi']
    show |w i| = (((Finset.univ.sup fun b => ‖w b‖₊) : NNReal) : ℝ)
    rw [hi, coe_nnnorm, Real.norm_eq_abs]
  have hp : ∀ n : ℕ, MeasurableSet {w : Fin (k + 1) → ℝ | |w (Fin.ofNat (k + 1) n)| = ‖w‖} :=
    fun n => measurableSet_eq_fun (measurable_pi_apply _).abs measurable_norm
  have hJ : Measurable fun w : Fin (k + 1) → ℝ => (Fin.ofNat (k + 1) (Nat.find (hex w))) :=
    Measurable.find (f := fun n _ => (Fin.ofNat (k + 1) n)) (fun n => measurable_const) hp hex
  have hB : Measurable fun w : Fin (k + 1) → ℝ =>
      (if 0 ≤ w (Fin.ofNat (k + 1) (Nat.find (hex w))) then (1 : ℝ) else -1) :=
    Measurable.find (f := fun n w => if 0 ≤ w (Fin.ofNat (k + 1) n) then (1 : ℝ) else -1)
      (fun n => Measurable.ite (measurableSet_le measurable_const (measurable_pi_apply _))
        measurable_const measurable_const) hp hex
  refine ⟨fun ω => if 0 ≤ (γ *ᵥ z ω) (Fin.ofNat (k + 1) (Nat.find (hex (γ *ᵥ z ω)))) then 1 else -1,
    fun ω => (Fin.ofNat (k + 1) (Nat.find (hex (γ *ᵥ z ω)))), hB.comp hv, hJ.comp hv, ?_⟩
  intro ω
  have hs := Nat.find_spec (hex (γ *ᵥ z ω))
  dsimp only
  split_ifs with h
  · refine ⟨Or.inr rfl, ?_⟩
    have := abs_of_nonneg h
    linarith
  · refine ⟨Or.inl rfl, ?_⟩
    have := abs_of_neg (lt_of_not_ge h)
    linarith
