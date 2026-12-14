import OMAStatements.S_mo_200038
import Mathlib

-- Problem: mo-200038
-- Upstream: https://mathoverflow.net/questions/200038
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_200038.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro q E N E' N' hq hN hE hNd
    dsimp only
    have hp : 0 < (N 0) ^ (2 / q) := Real.rpow_pos_of_pos hN _
    constructor
    · unfold OMA.S_mo_200038.rayleighQuotient
      have hD := hNd.rpow_const (p := 2 / q) (Or.inl hN.ne')
      have he : (2 - q) / q = 2 / q - 1 := by
        field_simp
      have hval :
          (E' - (2 / q) * (E 0 / (N 0) ^ (2 / q)) * (N 0) ^ ((2 - q) / q) * N') /
              (N 0) ^ (2 / q) =
            (E' * (N 0) ^ (2 / q) - E 0 * (N' * (2 / q) * (N 0) ^ (2 / q - 1))) /
              ((N 0) ^ (2 / q)) ^ 2 := by
        rw [he]
        field_simp
      rw [hval]
      exact hE.fun_div hD hp.ne'
    · rw [div_eq_zero_iff]
      simp [hp.ne', sub_eq_zero]
  · intro Ω B V D
    dsimp only
    let k : ℝ := D.E0 / D.N0 ^ (2 / D.q) * D.N0 ^ ((2 - D.q) / D.q)
    let f : Ω → ℝ := fun x => D.lapU x + k * D.uPow x
    let g : B → ℝ := fun y => D.dnuU y + D.α * D.trU y
    change D.IsStationary ↔ (∀ x, f x = 0) ∧ (∀ y, g y = 0)
    have hf (φ : V) : D.laplacianPair f φ =
        D.laplacianPair D.lapU φ + k * D.laplacianPair D.uPow φ := by
      exact (D.laplacianPair_add _ _ _).trans
        (congrArg _ (D.laplacianPair_smul k D.uPow φ))
    have hg (φ : V) : D.normalPair g φ =
        D.normalPair D.dnuU φ + D.α * D.normalPair D.trU φ := by
      exact (D.normalPair_add _ _ _).trans
        (congrArg _ (D.normalPair_smul D.α D.trU φ))
    have hw : D.IsStationary ↔ ∀ φ, D.laplacianPair f φ = D.normalPair g φ := by
      unfold OMA.S_mo_200038.RobinVariationalData.IsStationary
      dsimp only
      have hc (φ : V) :
          (2 / D.q) * (D.E0 / D.N0 ^ (2 / D.q)) *
            D.N0 ^ ((2 - D.q) / D.q) * (D.q * D.lqPair φ) = 2 * (k * D.lqPair φ) := by
        dsimp [k]
        have hq := D.hq.ne'
        have hp := (Real.rpow_pos_of_pos D.hN0 (2 / D.q)).ne'
        field_simp
      constructor
      · intro h φ
        specialize h φ
        rw [hc, D.green_identity, D.bdryPair_eq, D.lqPair_eq] at h
        rw [hf, hg]
        linarith
      · intro h φ
        specialize h φ
        rw [hf, hg] at h
        rw [hc, D.green_identity, D.bdryPair_eq, D.lqPair_eq]
        linarith
    rw [hw]
    constructor
    · intro h
      have hi : ∀ x, f x = 0 := D.fundamental_interior f (fun φ hφ => by
        rw [h φ, D.normalPair_vanishes g φ hφ])
      have hzero : f = fun _ => 0 := funext hi
      refine ⟨hi, D.fundamental_boundary g ?_⟩
      intro φ
      rw [← h φ, hzero, D.laplacianPair_zero]
    · rintro ⟨hi, hb⟩ φ
      rw [show f = (fun _ => 0) from funext hi,
        show g = (fun _ => 0) from funext hb, D.laplacianPair_zero, D.normalPair_zero]
  · intro q c E0 N0 hq hc hN
    have hcq : 0 < c ^ q := Real.rpow_pos_of_pos hc _
    have hp : 0 < N0 ^ (2 / q) := Real.rpow_pos_of_pos hN _
    have he : q * (2 / q) = 2 := by field_simp
    have he' : q * ((2 - q) / q) = 2 - q := by field_simp
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [Real.mul_rpow hcq.le hN.le, ← Real.rpow_mul hc.le, he, Real.rpow_two]
      field_simp
    · rw [Real.mul_rpow hcq.le hN.le, ← Real.rpow_mul hc.le, he']
      calc
        c ^ (2 - q) * N0 ^ ((2 - q) / q) * c ^ (q - 1) =
            (c ^ (2 - q) * c ^ (q - 1)) * N0 ^ ((2 - q) / q) := by ring
        _ = c * N0 ^ ((2 - q) / q) := by
          rw [← Real.rpow_add hc, show 2 - q + (q - 1) = 1 by ring, Real.rpow_one]
    · rintro (rfl | rfl)
      · simp
      · simp
    · intro hne hq2 h
      have hm : (E0 / N0 ^ (2 / q)) * N0 ^ (2 / q) = E0 := div_mul_cancel₀ _ hp.ne'
      have hp' : N0 ^ (2 / q) = N0 := mul_left_cancel₀ hne (hm.trans h)
      by_contra hn
      have heq := (Real.rpow_right_inj hN hn).mp
        (hp'.trans (Real.rpow_one N0).symm)
      apply hq2
      field_simp at heq
      linarith
  · intro ω α hω hb
    dsimp only
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x
      have hlin : HasDerivAt (fun x : ℝ => ω * x) ω x := by
        simpa using (hasDerivAt_id x).const_mul ω
      refine ⟨?_, ?_, ?_⟩
      · rw [show -ω * Real.sin (ω * x) = -Real.sin (ω * x) * ω by ring]
        exact hlin.cos
      · rw [show -(ω ^ 2) * Real.cos (ω * x) = -ω * (Real.cos (ω * x) * ω) by ring]
        exact hlin.sin.const_mul (-ω)
      · ring
    · simp
    · simp only [mul_one]
      linarith
    · simp only [mul_one, Real.sin_two_mul]
      have hωne := hω.ne'
      have h := congrArg (fun z : ℝ => z * Real.cos ω) hb
      have henergy : α * Real.cos ω ^ 2 = ω * Real.sin ω * Real.cos ω := by
        linear_combination -h
      rw [henergy]
      field_simp
      ring
