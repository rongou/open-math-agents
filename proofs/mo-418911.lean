import OMAStatements.S_mo_418911
import Mathlib

-- Problem: mo-418911
-- Upstream: https://mathoverflow.net/questions/418911
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_418911

open Polynomial WeierstrassCurve

private lemma cubic_singular {K : Type*} [Field K] [IsAlgClosed K]
    (P : Cubic K) (ha : P.a ≠ 0) (hd : P.discr = 0) :
    ∃ x : K, P.a * x ^ 3 + P.b * x ^ 2 + P.c * x + P.d = 0 ∧
      3 * P.a * x ^ 2 + 2 * P.b * x + P.c = 0 := by
  classical
  have hs : (P.toPoly.map (RingHom.id K)).Splits := IsAlgClosed.splits _
  obtain ⟨x, y, z, hroots⟩ := (Cubic.splits_iff_roots_eq_three ha).mp hs
  have hne : ¬ (x ≠ y ∧ x ≠ z ∧ y ≠ z) := by
    intro h
    exact (Cubic.discr_ne_zero_iff_roots_ne ha hroots).mpr h hd
  have hb := Cubic.b_eq_three_roots ha hroots
  have hc := Cubic.c_eq_three_roots ha hroots
  have he := Cubic.d_eq_three_roots ha hroots
  simp only [RingHom.id_apply] at hb hc he
  push Not at hne
  rcases eq_or_ne x y with rfl | hxy
  · exact ⟨x, by rw [hb, hc, he]; ring, by rw [hb, hc]; ring⟩
  rcases eq_or_ne x z with rfl | hxz
  · exact ⟨x, by rw [hb, hc, he]; ring, by rw [hb, hc]; ring⟩
  have hyz : y = z := hne hxy hxz
  subst z
  exact ⟨y, by rw [hb, hc, he]; ring, by rw [hb, hc]; ring⟩

private lemma smooth_discriminant {K : Type*} [Field K] [IsAlgClosed K]
    (W : WeierstrassCurve.Affine K)
    (hs : ∀ x y, W.Equation x y → W.Nonsingular x y) : W.Δ ≠ 0 := by
  intro hd
  by_cases h2 : (2 : K) = 0
  · have hchar : ringChar K = 2 := by
      rcases (Nat.dvd_prime Nat.prime_two).mp (ringChar.dvd (x := 2) h2) with h | h
      · exact False.elim (CharP.char_ne_one (R := K) (ringChar K) h)
      · exact h
    let : CharP K 2 := ringChar.of_eq hchar
    have h3 : (3 : K) = 1 := by linear_combination h2
    by_cases ha : W.a₁ = 0
    · have ha3 : W.a₃ = 0 := by
        rw [W.Δ_of_char_two, ha] at hd
        simpa using hd
      obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq (-W.a₄) (n := 2) (by decide)
      obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq
        (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆) (n := 2) (by decide)
      have hE : W.Equation x y := by
        rw [W.equation_iff]
        simpa [ha, ha3] using hy
      have hn := (W.nonsingular_iff' x y).mp (hs x y hE)
      rcases hn.2 with hn | hn
      · apply hn
        simp [ha, h2, h3, hx]
      · exact hn (by simp [h2, ha, ha3])
    · let x := -W.a₃ / W.a₁
      let y := (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄) / W.a₁
      have hx : W.a₁ * x + W.a₃ = 0 := by
        dsimp [x]
        field_simp
        ring
      have hy : W.a₁ * y = 3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ := by
        dsimp [y]
        field_simp
      let V := (VariableChange.mk 1 x 0 y) • W
      have hv1 : V.a₁ = W.a₁ := by
        simp [V, variableChange_a₁]
      have hv3 : V.a₃ = 0 := by
        simp only [V, variableChange_a₃, inv_one, Units.val_one, one_pow, one_mul, h2,
          zero_mul, add_zero]
        linear_combination hx
      have hv4 : V.a₄ = 0 := by
        simp only [V, variableChange_a₄, inv_one, Units.val_one, one_pow, one_mul, mul_zero,
          zero_mul, sub_zero, add_zero]
        linear_combination -hy
      have hvd : V.Δ = 0 := by
        simp [V, variableChange_Δ, hd]
      have hv6 : V.a₆ = 0 := by
        rw [V.Δ_of_char_two, V.b₈_of_char_two, hv3, hv4] at hvd
        have hh : V.a₁ ^ 4 * (V.a₁ ^ 2 * V.a₆) = 0 := by simpa using hvd
        have hv : V.a₁ ≠ 0 := by rwa [hv1]
        exact (mul_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left (pow_ne_zero _ hv))).resolve_left
          (pow_ne_zero _ hv)
      have hE : W.Equation x y := (W.equation_iff_variableChange x y).mpr
        ((Affine.equation_zero).mpr hv6)
      have hN := (W.nonsingular_iff_variableChange x y).mp (hs x y hE)
      change V.toAffine.Nonsingular 0 0 at hN
      rw [Affine.nonsingular_zero, hv3, hv4] at hN
      simp at hN
  · let P : Cubic K := ⟨4, W.b₂, 2 * W.b₄, W.b₆⟩
    have ha : P.a ≠ 0 := by
      change (4 : K) ≠ 0
      have h : (4 : K) = 2 * 2 := by ring
      rw [h]
      exact mul_ne_zero h2 h2
    have hdisc : P.discr = 0 := by
      change W.b₂ ^ 2 * (2 * W.b₄) ^ 2 - 4 * 4 * (2 * W.b₄) ^ 3 -
        4 * W.b₂ ^ 3 * W.b₆ - 27 * 4 ^ 2 * W.b₆ ^ 2 +
        18 * 4 * W.b₂ * (2 * W.b₄) * W.b₆ = 0
      unfold WeierstrassCurve.Δ at hd
      linear_combination 16 * hd + 4 * W.b₂ ^ 2 * W.b_relation
    obtain ⟨x, hx, hx'⟩ := cubic_singular P ha hdisc
    change 4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆ = 0 at hx
    change 3 * 4 * x ^ 2 + 2 * W.b₂ * x + 2 * W.b₄ = 0 at hx'
    let y := -(W.a₁ * x + W.a₃) / 2
    have hy : 2 * y + W.a₁ * x + W.a₃ = 0 := by
      dsimp [y]
      field_simp
      ring
    simp only [WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆] at hx hx'
    have he : W.Equation x y := by
      rw [W.equation_iff']
      apply (mul_right_inj' (mul_ne_zero h2 h2)).mp
      linear_combination -hx + (2 * y + W.a₁ * x + W.a₃) * hy
    have hn := (W.nonsingular_iff' x y).mp (hs x y he)
    rcases hn.2 with hn | hn
    · apply hn
      apply (mul_right_inj' (mul_ne_zero h2 h2)).mp
      linear_combination 2 * W.a₁ * hy - hx'
    · exact hn hy

end OMA.Aux_mo_418911

theorem OMA.solution : type_of% @OMA.S_mo_418911.main := by
  intro p hp hps W hW
  have h := OMA.Aux_mo_418911.smooth_discriminant _ hW.1
  rw [OMA.S_mo_418911.geometricReduction, WeierstrassCurve.map_Δ] at h
  have hu : IsUnit W.Δ := (IsLocalRing.residue_ne_zero_iff_isUnit _).mp (by
    intro hz
    apply h
    simp [hz])
  exact (PadicComplexInt.integers p).isUnit_iff_valuation_eq_one.mp hu
