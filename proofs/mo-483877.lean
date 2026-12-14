import OMAStatements.S_mo_483877
import Mathlib.Algebra.Field.Basic

namespace OMA.P_mo_483877

open OMA.S_mo_483877

private lemma isCocycle_comp {Γ M P : Type*} [Group Γ] [Group M] [Group P]
    [MulDistribMulAction Γ M] [MulDistribMulAction Γ P]
    (j : M →* P) (hj : IsEquivariant Γ j) {a : Γ → M} (ha : IsCocycle a) :
    IsCocycle (j ∘ a) := by
  intro σ τ
  change j (a (σ * τ)) = j (a σ) * (σ • j (a τ))
  rw [ha σ τ, map_mul, hj σ (a τ)]

private lemma levi_to_parabolic_inj {Γ M P : Type} [Group Γ] [Group M] [Group P]
    [MulDistribMulAction Γ M] [MulDistribMulAction Γ P]
    (j : M →* P) (r : P →* M)
    (_hj : IsEquivariant Γ j) (hr : IsEquivariant Γ r)
    (hrj : ∀ m : M, r (j m) = m)
    (a b : Γ → M) (_ha : IsCocycle a) (_hb : IsCocycle b)
    (hcoh : Cohomologous (j ∘ a) (j ∘ b)) :
    Cohomologous a b := by
  rcases hcoh with ⟨p, hp⟩
  refine ⟨r p, fun σ => ?_⟩
  have h1 : j (b σ) = p⁻¹ * j (a σ) * (σ • p) := hp σ
  calc
    b σ = r (j (b σ)) := (hrj (b σ)).symm
    _ = r (p⁻¹ * j (a σ) * (σ • p)) := by rw [h1]
    _ = r p⁻¹ * r (j (a σ)) * r (σ • p) := by rw [map_mul, map_mul]
    _ = (r p)⁻¹ * a σ * (σ • r p) := by rw [map_inv, hrj (a σ), hr σ p]

private lemma parabolic_to_ambient_inj {Γ P G : Type} [Group Γ] [Group P] [Group G]
    [MulDistribMulAction Γ P] [MulDistribMulAction Γ G]
    (ι : P →* G) (hι_inj : Function.Injective ι) (hι_eq : IsEquivariant Γ ι)
    (a b : Γ → P) (_ha : IsCocycle a) (_hb : IsCocycle b)
    (hbruhat : HasBruhatLifting ι a)
    (hcoh : Cohomologous (ι ∘ a) (ι ∘ b)) :
    Cohomologous a b := by
  rcases hcoh with ⟨g, hg⟩
  have hstep : ∀ σ : Γ, g * ι (b σ) = ι (a σ) * (σ • g) := by
    intro σ
    have h1 : ι (b σ) = g⁻¹ * ι (a σ) * (σ • g) := hg σ
    rw [h1, ← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul]
  have hcoset : ∀ σ : Γ, ∃ p : P, twistedAct (ι ∘ a) σ g = g * ι p := by
    intro σ
    refine ⟨b σ * (a σ)⁻¹, ?_⟩
    change ι (a σ) * (σ • g) * (ι (a σ))⁻¹ = g * ι (b σ * (a σ)⁻¹)
    rw [← hstep σ, mul_assoc, map_mul, map_inv]
  rcases hbruhat g hcoset with ⟨p0, hp0⟩
  refine ⟨p0⁻¹, fun σ => ?_⟩
  have hfix : ι (a σ) * (σ • (g * ι p0)) * (ι (a σ))⁻¹ = g * ι p0 := hp0 σ
  have hmul : ι (a σ) * (σ • (g * ι p0)) = g * ι p0 * ι (a σ) := by
    calc
      ι (a σ) * (σ • (g * ι p0))
          = ι (a σ) * (σ • (g * ι p0)) * (ι (a σ))⁻¹ * ι (a σ) := by
            rw [mul_assoc, inv_mul_cancel, mul_one]
      _ = g * ι p0 * ι (a σ) := by rw [hfix]
  have hcancel : ι (b σ) * ι (σ • p0) = ι p0 * ι (a σ) := by
    apply mul_left_cancel (a := g)
    calc
      g * (ι (b σ) * ι (σ • p0)) = g * ι (b σ) * ι (σ • p0) := (mul_assoc _ _ _).symm
      _ = ι (a σ) * (σ • g) * (σ • ι p0) := by rw [hstep σ, hι_eq σ p0]
      _ = ι (a σ) * ((σ • g) * (σ • ι p0)) := mul_assoc _ _ _
      _ = ι (a σ) * (σ • (g * ι p0)) := by rw [smul_mul']
      _ = g * ι p0 * ι (a σ) := hmul
      _ = g * (ι p0 * ι (a σ)) := mul_assoc _ _ _
  have hP : b σ * (σ • p0) = p0 * a σ := by
    apply hι_inj
    rw [map_mul, map_mul]
    exact hcancel
  have hinv_smul : (σ • p0) * (σ • p0⁻¹) = 1 := by
    rw [← smul_mul', mul_inv_cancel, smul_one]
  calc
    b σ = b σ * ((σ • p0) * (σ • p0⁻¹)) := by rw [hinv_smul, mul_one]
    _ = b σ * (σ • p0) * (σ • p0⁻¹) := (mul_assoc _ _ _).symm
    _ = p0 * a σ * (σ • p0⁻¹) := by rw [hP]
    _ = (p0⁻¹)⁻¹ * a σ * (σ • p0⁻¹) := by rw [inv_inv]

private lemma levi_to_ambient_inj {Γ M P G : Type} [Group Γ] [Group M] [Group P] [Group G]
    [MulDistribMulAction Γ M] [MulDistribMulAction Γ P] [MulDistribMulAction Γ G]
    (j : M →* P) (r : P →* M) (ι : P →* G)
    (hι_inj : Function.Injective ι)
    (hj : IsEquivariant Γ j) (hr : IsEquivariant Γ r) (hι_eq : IsEquivariant Γ ι)
    (hrj : ∀ m : M, r (j m) = m)
    (a b : Γ → M) (ha : IsCocycle a) (hb : IsCocycle b)
    (hbruhat : HasBruhatLifting ι (j ∘ a))
    (hcoh : Cohomologous ((ι.comp j) ∘ a) ((ι.comp j) ∘ b)) :
    Cohomologous a b := by
  have hja : IsCocycle (j ∘ a) := isCocycle_comp j hj ha
  have hjb : IsCocycle (j ∘ b) := isCocycle_comp j hj hb
  have hcohP : Cohomologous (j ∘ a) (j ∘ b) :=
    parabolic_to_ambient_inj ι hι_inj hι_eq (j ∘ a) (j ∘ b) hja hjb hbruhat hcoh
  exact levi_to_parabolic_inj j r hj hr hrj a b ha hb hcohP

private lemma gl2_concrete_realization {K : Type} [Field K] [DecidableEq K] :
    (∀ X Y : Mat2 K, IsBorel2 X → IsBorel2 Y →
      IsGL2 X ∧ IsTorus2 (borelProj X) ∧
        borelProj (mat2Mul X Y) = mat2Mul (borelProj X) (borelProj Y)) ∧
    (∀ T : Mat2 K, IsTorus2 T → IsBorel2 T ∧ borelProj T = T) ∧
    (∀ X : Mat2 K, IsBorel2 X →
      ∃ T U : Mat2 K, IsTorus2 T ∧ IsUnip2 U ∧ X = mat2Mul T U) ∧
    (∀ x y : K, x ≠ 0 ∨ y ≠ 0 →
      ∃ g : Mat2 K, IsGL2 g ∧ g.a = x ∧ g.c = y) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro X Y hX hY
    rcases hX with ⟨hXc, hXa, hXd⟩
    rcases hY with ⟨hYc, _hYa, _hYd⟩
    refine ⟨?_, ⟨rfl, rfl, hXa, hXd⟩, ?_⟩
    · unfold IsGL2 mat2Det
      rw [hXc, mul_zero, sub_zero]
      exact mul_ne_zero hXa hXd
    · unfold borelProj mat2Mul
      simp [hXc, hYc]
  · intro T hT
    rcases T with ⟨a, b, c, d⟩
    rcases hT with ⟨hb, hc, ha, hd⟩
    dsimp at hb hc ha hd
    refine ⟨⟨hc, ha, hd⟩, ?_⟩
    unfold borelProj
    simp [hb, hc]
  · intro X hX
    rcases X with ⟨a, b, c, d⟩
    rcases hX with ⟨hc, ha, hd⟩
    dsimp at hc ha hd
    refine ⟨⟨a, 0, 0, d⟩, ⟨1, a⁻¹ * b, 0, 1⟩, ⟨rfl, rfl, ha, hd⟩, ⟨rfl, rfl, rfl⟩, ?_⟩
    unfold mat2Mul
    simp [hc, mul_inv_cancel_left₀ ha]
  · intro x y hxy
    by_cases hx : x = 0
    · have hy : y ≠ 0 := by
        rcases hxy with h | h
        · exact absurd hx h
        · exact h
      refine ⟨⟨0, 1, y, 0⟩, ?_, hx.symm, rfl⟩
      unfold IsGL2 mat2Det
      simp [hy]
    · refine ⟨⟨x, 0, y, 1⟩, ?_, rfl, rfl⟩
      unfold IsGL2 mat2Det
      simp [hx]

private lemma additive_hilbert90 {K : Type} [Field K] (σ : K → K)
    (h2 : (2 : K) ≠ 0)
    (hadd : ∀ x y : K, σ (x + y) = σ x + σ y)
    (hmul : ∀ x y : K, σ (x * y) = σ x * σ y)
    (hone : σ 1 = 1)
    (_hinv : ∀ x : K, σ (σ x) = x)
    (u : K) (hu : u + σ u = 0) :
    ∃ v : K, u = v - σ v := by
  have hσ2 : σ 2 = 2 := by
    calc
      σ (2 : K) = σ (1 + 1) := by rw [one_add_one_eq_two]
      _ = σ 1 + σ 1 := hadd 1 1
      _ = 1 + 1 := by rw [hone]
      _ = 2 := one_add_one_eq_two
  have hσ2inv : σ (2 : K)⁻¹ = (2 : K)⁻¹ := by
    apply mul_left_cancel₀ h2
    calc
      (2 : K) * σ (2 : K)⁻¹ = σ 2 * σ (2 : K)⁻¹ := by rw [hσ2]
      _ = σ ((2 : K) * (2 : K)⁻¹) := (hmul 2 (2 : K)⁻¹).symm
      _ = σ 1 := by rw [mul_inv_cancel₀ h2]
      _ = 1 := hone
      _ = (2 : K) * (2 : K)⁻¹ := (mul_inv_cancel₀ h2).symm
  have hσu : σ u = -u := eq_neg_of_add_eq_zero_right hu
  refine ⟨(2 : K)⁻¹ * u, ?_⟩
  calc
    u = (1 : K) * u := (one_mul u).symm
    _ = ((2 : K) * (2 : K)⁻¹) * u := by rw [mul_inv_cancel₀ h2]
    _ = (((1 : K) + 1) * (2 : K)⁻¹) * u := by rw [one_add_one_eq_two]
    _ = ((2 : K)⁻¹ + (2 : K)⁻¹) * u := by rw [add_mul, one_mul]
    _ = (2 : K)⁻¹ * u + (2 : K)⁻¹ * u := add_mul _ _ _
    _ = (2 : K)⁻¹ * u - (2 : K)⁻¹ * (-u) := by rw [mul_neg, sub_neg_eq_add]
    _ = (2 : K)⁻¹ * u - σ (2 : K)⁻¹ * σ u := by rw [hσ2inv, hσu]
    _ = (2 : K)⁻¹ * u - σ ((2 : K)⁻¹ * u) := by rw [hmul]

end OMA.P_mo_483877

theorem OMA.solution : type_of% @OMA.S_mo_483877.main := by
  exact ⟨@OMA.P_mo_483877.levi_to_parabolic_inj,
    @OMA.P_mo_483877.parabolic_to_ambient_inj,
    @OMA.P_mo_483877.levi_to_ambient_inj,
    @OMA.P_mo_483877.gl2_concrete_realization,
    @OMA.P_mo_483877.additive_hilbert90⟩
