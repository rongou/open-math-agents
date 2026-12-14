import OMAStatements.S_mo_469330

/- Credit: @bigdegenenergy.
   The central involution splits the weight question by parity. The incompatible weights
   vanish by irreducibility alone. The Banach example and the Hilbert multiplicity bound
   for compatible weights are left as separate hypotheses. -/

namespace OMA.R_mo_469330_R1

open OMA.S_mo_469330

def H1 : Prop :=
  ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V]
    (ρ : SL2 →* (V ≃L[ℂ] V)), irreducible ρ →
    ∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧
      (∀ v : V, ρ (rotation Real.pi) v = ε • v) ∧
      ∀ (m : ℤ) (v : V), (-1 : ℂ) ^ m ≠ ε → hasWeight ρ m v → v = 0

-- The nonadmissible Banach example, with a subspace witnessing infinite multiplicity.
def H2 : Prop :=
  letI : TopologicalSpace SL2 :=
    TopologicalSpace.induced (fun A : SL2 => (A : Matrix (Fin 2) (Fin 2) ℝ)) inferInstance
  ∃ B : BanachData,
    letI : NormedAddCommGroup B.V := B.ng
    letI : NormedSpace ℂ B.V := B.ns
    letI : CompleteSpace B.V := B.cp
    ∃ ρ : SL2 →* (B.V ≃L[ℂ] B.V),
      Continuous (fun p : SL2 × B.V => ρ p.1 p.2) ∧ irreducible ρ ∧
      (∀ g, Isometry (ρ g)) ∧
      ∃ (m : ℤ) (W : Submodule ℂ B.V),
        ¬ Module.Finite ℂ W ∧ ∀ v ∈ W, hasWeight ρ m v

-- Only the weights compatible with the central action require the Hilbert-space bound.
def H3 : Prop :=
  letI : TopologicalSpace SL2 :=
    TopologicalSpace.induced (fun A : SL2 => (A : Matrix (Fin 2) (Fin 2) ℝ)) inferInstance
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (ρ : SL2 →* (H ≃L[ℂ] H)),
    Continuous (fun p : SL2 × H => ρ p.1 p.2) → irreducible ρ →
    (∀ g, Isometry (ρ g)) →
    ∀ m : ℤ, (∀ v : H, ρ (rotation Real.pi) v = ((-1 : ℂ) ^ m) • v) →
    ∃ n : ℕ, ¬∃ v : Fin n → H, LinearIndependent ℂ v ∧ ∀ i, hasWeight ρ m (v i)

theorem rotation_pi_matrix :
    (rotation Real.pi : Matrix (Fin 2) (Fin 2) ℝ) = -1 := by
  rw [OMA.S_mo_469330.rotation, Matrix.SpecialLinearGroup.coe_mk]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Real.cos_pi, Real.sin_pi, Matrix.one_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one]

theorem central_parity : H1 := by
  intro V _ _ ρ hirr
  let z : SL2 := rotation Real.pi
  have hz : (z : Matrix (Fin 2) (Fin 2) ℝ) = -1 := rotation_pi_matrix
  have hzz : z * z = 1 := by
    apply Matrix.SpecialLinearGroup.ext
    intro i j
    change ((↑(z * z) : Matrix (Fin 2) (Fin 2) ℝ) i j) =
      (↑(1 : SL2) : Matrix (Fin 2) (Fin 2) ℝ) i j
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_one, hz]
    simp
  have hzg (g : SL2) : z * g = g * z := by
    apply Matrix.SpecialLinearGroup.ext
    intro i j
    change ((↑(z * g) : Matrix (Fin 2) (Fin 2) ℝ) i j) =
      (↑(g * z) : Matrix (Fin 2) (Fin 2) ℝ) i j
    simp only [Matrix.SpecialLinearGroup.coe_mul, hz, neg_mul, mul_neg, one_mul, mul_one]
  have hmul (g h : SL2) (v : V) : ρ (g * h) v = ρ g (ρ h v) := by
    rw [map_mul]
    rfl
  have hT2 (v : V) : ρ z (ρ z v) = v := by
    rw [← hmul, hzz, map_one]
    rfl
  let F : V →L[ℂ] V := (ρ z).toContinuousLinearMap - ContinuousLinearMap.id ℂ V
  have hfixed (v : V) : v ∈ F.ker ↔ ρ z v = v := by
    change ρ z v - v = 0 ↔ _
    exact sub_eq_zero
  have hinv (g : SL2) (v : V) (hv : v ∈ F.ker) : ρ g v ∈ F.ker := by
    rw [hfixed] at hv ⊢
    rw [← hmul, hzg, hmul, hv]
  have hsign : ∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧ ∀ v : V, ρ z v = ε • v := by
    rcases hirr F.ker F.isClosed_ker hinv with hbot | htop
    · refine ⟨-1, Or.inr rfl, fun v => ?_⟩
      have hw : ρ z v + v ∈ F.ker := by
        rw [hfixed, map_add, hT2, add_comm v]
      rw [hbot, Submodule.mem_bot] at hw
      simpa only [neg_one_smul] using eq_neg_of_add_eq_zero_left hw
    · refine ⟨1, Or.inl rfl, fun v => ?_⟩
      rw [one_smul, ← hfixed, htop]
      exact Submodule.mem_top
  obtain ⟨ε, hε, hscalar⟩ := hsign
  refine ⟨ε, hε, hscalar, fun m v hdiff hw => ?_⟩
  have hchar : Complex.exp ((m : ℂ) * (Real.pi : ℂ) * Complex.I) = (-1 : ℂ) ^ m := by
    rw [mul_assoc, Complex.exp_int_mul, Complex.exp_pi_mul_I]
  have heq : ((-1 : ℂ) ^ m) • v = ε • v := by
    rw [← hchar, ← hw Real.pi]
    exact hscalar v
  have hzsmul : (((-1 : ℂ) ^ m) - ε) • v = 0 := by
    rw [sub_smul, heq, sub_self]
  exact (smul_eq_zero.mp hzsmul).resolve_left (sub_ne_zero.mpr hdiff)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_469330.main := by
  intro h1 h2 h3
  constructor
  · obtain ⟨B, ρ, hc, hirr, hiso, m, W, hinfinite, hW⟩ := h2
    letI : NormedAddCommGroup B.V := B.ng
    letI : NormedSpace ℂ B.V := B.ns
    refine ⟨B, ρ, hc, hirr, hiso, m, fun n => ?_⟩
    have hrank : Cardinal.aleph0 ≤ Module.rank ℂ W :=
      le_of_not_gt (fun h => hinfinite (Module.rank_lt_aleph0_iff.mp h))
    obtain ⟨v, hv⟩ := exists_linearIndependent_of_le_rank
      ((Cardinal.natCast_lt_aleph0 (n := n)).le.trans hrank)
    refine ⟨fun i => (v i : B.V), hv.map' W.subtype ?_, fun i => hW _ (v i).property⟩
    exact LinearMap.ker_eq_bot.mpr W.subtype_injective
  · intro H _ _ _ ρ hc hirr hiso m
    obtain ⟨ε, _, hscalar, hzero⟩ := h1 H ρ hirr
    by_cases hcompat : (-1 : ℂ) ^ m = ε
    · exact h3 H ρ hc hirr hiso m (by simpa only [hcompat] using hscalar)
    · refine ⟨2, ?_⟩
      rintro ⟨v, hv, hw⟩
      exact hv.ne_zero (0 : Fin 2) (hzero m (v 0) hcompat (hw 0))

end OMA.R_mo_469330_R1
