import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R3
import Mathlib

-- Credit: @coulterj, with Codex (gpt-6.2-astra).
-- uses note #696907
-- The six j-values and the need to distinguish isogenous partners were posted by
-- @brennanmceachran. @MechaNuggan identified the two residual cases in note #633563.
-- CDT Lemma 7.2.3, BCDT section 10 (corrigendum), Daniels Proposition 6.6 and Table 4.
-- The long equations are LMFDB 50.a1 through 50.a4 and 338.d1 through 338.d2.
-- H1 and H2 concern rational points on modular curves, with no modular-form output.
-- H3 asks for coefficient matching only on the six explicit quadratic twist families.

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R3_H4_R2

/-- The rational cyclic 15-isogeny classification, in terms of a geometric generator. -/
def H1 : Prop := ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
  (∃ P : E.galoisRepresentation.V, addOrderOf P = 15 ∧
    ∀ σ : Field.absoluteGaloisGroup ℚ, E.galoisRepresentation.ρ σ P ∈ AddSubgroup.zmultiples P) →
  E.j = -349938025/8 ∨ E.j = -121945/32 ∨ E.j = -25/2 ∨ E.j = 46969655/32768

/-- The split-Cartan rational-point calculation in the remaining order-five case. -/
def H2 : Prop := ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
  (¬∃ H : AddSubgroup E.galoisRepresentation.V, Nat.card H = 3 ∧
    ∀ σ : Field.absoluteGaloisGroup ℚ, ∀ x ∈ H, E.galoisRepresentation.ρ σ x ∈ H) →
  (∀ σ τ : Field.absoluteGaloisGroup ℚ,
    (∀ w : AlgebraicClosure ℚ, w ^ 2 = -3 → σ.toAlgHom w = w ∧ τ.toAlgHom w = w) →
    ∀ x : E.galoisRepresentation.V, 3 • x = 0 →
      E.galoisRepresentation.ρ σ (E.galoisRepresentation.ρ τ x) =
      E.galoisRepresentation.ρ τ (E.galoisRepresentation.ρ σ x)) →
  (∃ H : AddSubgroup E.galoisRepresentation.V, Nat.card H = 5 ∧
    ∀ σ : Field.absoluteGaloisGroup ℚ, ∀ x ∈ H, E.galoisRepresentation.ρ σ x ∈ H) →
  E.j = -1680914269/32768 ∨ E.j = 1331/8

/-- Quadratic twists of the six specified models, including their bad local factors. -/
def H3 : Prop := ∀ (W : WeierstrassCurve ℤ), W ∈ [⟨1,0,1,-126,-552⟩, ⟨1,0,1,-76,298⟩, ⟨1,0,1,-1,-2⟩,
        ⟨1,0,1,549,-2202⟩, ⟨1,1,1,-322,2127⟩, ⟨1,1,1,3,-5⟩] →
  ∀ (d : ℚ), d ≠ 0 → ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    E.c₄ = (W.c₄ : ℚ)*d^2 → E.c₆ = (W.c₆ : ℚ)*d^3 →
    ∃ N : ℕ, 0 < N ∧
      ∃ f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2,
        ∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)


/-- Two cyclic kernels of relatively prime orders 3 and 5 together define a
cyclic kernel of order 15. The multiples 10P and 6P recover the generators. -/
theorem stable_cyclic_fifteen {G : Type*} [AddCommGroup G] (A B : AddSubgroup G)
    (ha : Nat.card A = 3) (hb : Nat.card B = 5) :
    ∃ P : G, addOrderOf P = 15 ∧ AddSubgroup.zmultiples P = A ⊔ B := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨x, hx⟩ := A.isAddCyclic_iff_exists_zmultiples_eq_top.mp (isAddCyclic_of_prime_card ha)
  obtain ⟨y, hy⟩ := B.isAddCyclic_iff_exists_zmultiples_eq_top.mp (isAddCyclic_of_prime_card hb)
  have ox : addOrderOf x = 3 := by rwa [← Nat.card_zmultiples, hx]
  have oy : addOrderOf y = 5 := by rwa [← Nat.card_zmultiples, hy]
  refine ⟨x+y, ?_, ?_⟩
  · rw [(AddCommute.all x y).addOrderOf_add_eq_mul_addOrderOf_of_coprime (by rw [ox, oy]; decide), ox, oy]
  · rw [← hx, ← hy]
    apply le_antisymm (AddSubgroup.zmultiples_le.mpr (AddSubgroup.add_mem_sup
      (AddSubgroup.mem_zmultiples x) (AddSubgroup.mem_zmultiples y)))
    apply sup_le <;> apply AddSubgroup.zmultiples_le.mpr
    · have h : (10 : ℕ) • (x+y) = x := by
        rw [nsmul_add, ← mod_addOrderOf_nsmul x 10, ← mod_addOrderOf_nsmul y 10, ox, oy]
        norm_num
      simpa only [h] using AddSubgroup.nsmul_mem_zmultiples (x+y) 10
    · have h : (6 : ℕ) • (x+y) = y := by
        rw [nsmul_add, ← mod_addOrderOf_nsmul x 6, ← mod_addOrderOf_nsmul y 6, ox, oy]
        norm_num
      simpa only [h] using AddSubgroup.nsmul_mem_zmultiples (x+y) 6

/-- Stability under each additive action follows from the same property for
both summands. In particular a generator need only be fixed up to a multiple. -/
theorem stable_generator_fifteen {G : Type*} [AddCommGroup G] {I : Type*}
    (ρ : I → G →+ G) (A B : AddSubgroup G) (ha : Nat.card A = 3) (hb : Nat.card B = 5)
    (hA : ∀ σ, ∀ x ∈ A, ρ σ x ∈ A) (hB : ∀ σ, ∀ x ∈ B, ρ σ x ∈ B) :
    ∃ P : G, addOrderOf P = 15 ∧ ∀ σ, ρ σ P ∈ AddSubgroup.zmultiples P := by
  obtain ⟨P, ho, he⟩ := stable_cyclic_fifteen A B ha hb
  refine ⟨P, ho, fun σ => ?_⟩
  have hP : P ∈ A ⊔ B := he ▸ AddSubgroup.mem_zmultiples P
  obtain ⟨a, ha, b, hb, hab⟩ := AddSubgroup.mem_sup.mp hP
  rw [he, ← hab, map_add]
  exact AddSubgroup.add_mem_sup (hA σ a ha) (hB σ b hb)

private theorem exists_weighted_scale {a b x y : ℚ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hx : x ≠ 0) (h : x^3*b^2 = a^3*y^2) :
    ∃ d : ℚ, d ≠ 0 ∧ x = a*d^2 ∧ y = b*d^3 := by
  have hy : y ≠ 0 := by
    rintro rfl
    simp [hx, hb] at h
  let d := a*y/(b*x)
  have hd : d ≠ 0 := div_ne_zero (mul_ne_zero ha hy) (mul_ne_zero hb hx)
  have h₂ : x = a*d^2 := by
    dsimp [d]
    field_simp
    linear_combination h
  have h₁ : d*b*x = a*y := by dsimp [d]; field_simp
  refine ⟨d, hd, h₂, ?_⟩
  apply mul_left_cancel₀ ha
  linear_combination -h₁ + d*b*h₂

theorem six_twist_invariants (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (hj : E.j = -349938025/8 ∨ E.j = -121945/32 ∨ E.j = -25/2 ∨ E.j = 46969655/32768 ∨
      E.j = -1680914269/32768 ∨ E.j = 1331/8) :
    ∃ (W : WeierstrassCurve ℤ) (d : ℚ), W ∈ [⟨1,0,1,-126,-552⟩, ⟨1,0,1,-76,298⟩, ⟨1,0,1,-1,-2⟩,
        ⟨1,0,1,549,-2202⟩, ⟨1,1,1,-322,2127⟩, ⟨1,1,1,3,-5⟩] ∧
      d ≠ 0 ∧ E.c₄ = (W.c₄ : ℚ)*d^2 ∧ E.c₆ = (W.c₆ : ℚ)*d^3 := by
  have orbits (W : WeierstrassCurve ℤ) (ha : (W.c₄ : ℚ) ≠ 0) (hb : (W.c₆ : ℚ) ≠ 0)
      (hΔ : (W.Δ : ℚ) ≠ 0) (h : E.j = (W.c₄ : ℚ)^3 / W.Δ) :
      ∃ d : ℚ, d ≠ 0 ∧ E.c₄ = (W.c₄ : ℚ)*d^2 ∧ E.c₆ = (W.c₆ : ℚ)*d^3 := by
    rw [WeierstrassCurve.j, Units.val_inv_eq_inv_val, inv_mul_eq_div, WeierstrassCurve.coe_Δ'] at h
    have he := (div_eq_div_iff E.isUnit_Δ.ne_zero hΔ).mp h
    have hx : E.c₄ ≠ 0 := by
      rintro hz
      simp [hz, ha, E.isUnit_Δ.ne_zero] at he
    have hw : (1728 : ℚ) * W.Δ = (W.c₄ : ℚ)^3 - (W.c₆ : ℚ)^2 := by exact_mod_cast W.c_relation
    apply exists_weighted_scale ha hb hx
    linear_combination E.c₄^3 * hw - (W.c₄ : ℚ)^3 * E.c_relation - 1728 * he
  rcases hj with h | h | h | h | h | h
  · let W : WeierstrassCurve ℤ := ⟨1,0,1,-126,-552⟩
    obtain ⟨d, hd, ha, hb⟩ := orbits W (by decide) (by decide) (by decide) (by
      rw [h]; norm_num [W, WeierstrassCurve.c₄, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
        WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈])
    exact ⟨W, d, by simp [W], hd, ha, hb⟩
  · let W : WeierstrassCurve ℤ := ⟨1,0,1,-76,298⟩
    obtain ⟨d, hd, ha, hb⟩ := orbits W (by decide) (by decide) (by decide) (by
      rw [h]; norm_num [W, WeierstrassCurve.c₄, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
        WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈])
    exact ⟨W, d, by simp [W], hd, ha, hb⟩
  · let W : WeierstrassCurve ℤ := ⟨1,0,1,-1,-2⟩
    obtain ⟨d, hd, ha, hb⟩ := orbits W (by decide) (by decide) (by decide) (by
      rw [h]; norm_num [W, WeierstrassCurve.c₄, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
        WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈])
    exact ⟨W, d, by simp [W], hd, ha, hb⟩
  · let W : WeierstrassCurve ℤ := ⟨1,0,1,549,-2202⟩
    obtain ⟨d, hd, ha, hb⟩ := orbits W (by decide) (by decide) (by decide) (by
      rw [h]; norm_num [W, WeierstrassCurve.c₄, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
        WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈])
    exact ⟨W, d, by simp [W], hd, ha, hb⟩
  · let W : WeierstrassCurve ℤ := ⟨1,1,1,-322,2127⟩
    obtain ⟨d, hd, ha, hb⟩ := orbits W (by decide) (by decide) (by decide) (by
      rw [h]; norm_num [W, WeierstrassCurve.c₄, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
        WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈])
    exact ⟨W, d, by simp [W], hd, ha, hb⟩
  · let W : WeierstrassCurve ℤ := ⟨1,1,1,3,-5⟩
    obtain ⟨d, hd, ha, hb⟩ := orbits W (by decide) (by decide) (by decide) (by
      rw [h]; norm_num [W, WeierstrassCurve.c₄, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
        WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈])
    exact ⟨W, d, by simp [W], hd, ha, hb⟩

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R3.H4 := by
  intro h1 h2 h3 E hE hres h5
  have hall : E.j = -349938025/8 ∨ E.j = -121945/32 ∨ E.j = -25/2 ∨
      E.j = 46969655/32768 ∨ E.j = -1680914269/32768 ∨ E.j = 1331/8 := by
    by_cases hs : ∃ H : AddSubgroup E.galoisRepresentation.V, Nat.card H = 3 ∧
        ∀ σ : Field.absoluteGaloisGroup ℚ, ∀ x ∈ H, E.galoisRepresentation.ρ σ x ∈ H
    · obtain ⟨A, ha, hA⟩ := hs
      obtain ⟨B, hb, hB⟩ := h5
      have h := stable_generator_fifteen (fun σ => (E.galoisRepresentation.ρ σ).toLinearMap.toAddMonoidHom)
        A B ha hb hA hB
      rcases h1 E h with h | h | h | h <;> simp [h]
    · have h := h2 E hs (fun σ τ hw x hx => by
        by_contra hn
        exact hres ⟨hs, σ, τ, hw, x, hx, hn⟩) h5
      rcases h with h | h <;> simp [h]
  obtain ⟨W, d, hW, hd, h4, h6⟩ := six_twist_invariants E hall
  exact h3 W hW d hd E h4 h6

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R3_H4_R2
