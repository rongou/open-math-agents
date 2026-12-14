import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

namespace OMA.S_mo_145385

/-- A subgroup of `SL(2, ℝ)` is discrete if the identity is isolated in the entrywise norm. -/
def IsDiscreteSL2 (Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ g ∈ Γ,
    (∀ i j : Fin 2, |g.1 i j - (1 : Matrix (Fin 2) (Fin 2) ℝ) i j| < ε) → g = 1

/-- Parabolic upper-triangular translation matrix `[[1, t], [0, 1]]` in `SL(2, ℝ)`. -/
def transMat (t : ℝ) : Matrix.SpecialLinearGroup (Fin 2) ℝ :=
  ⟨!![1, t; 0, 1], by simp [Matrix.det_fin_two]⟩

/-- A subgroup of `SL(2, ℝ)` has `∞` as a cusp if it contains a positive parabolic translation. -/
def HasCuspInfty (Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)) : Prop :=
  ∃ lam : ℝ, 0 < lam ∧ transMat lam ∈ Γ

/-- A subgroup of `SL(2, ℝ)` is maximal discrete if no strictly larger subgroup is discrete. -/
def IsMaximalDiscreteSL2 (Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)) : Prop :=
  IsDiscreteSL2 Γ ∧
    ∀ Δ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ), IsDiscreteSL2 Δ → Γ ≤ Δ → Δ = Γ

/-- The modular group `SL(2, ℤ)` embedded as a subgroup of `SL(2, ℝ)`. -/
def sl2Z : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ) where
  carrier := {g | ∀ i j : Fin 2, ∃ n : ℤ, g.1 i j = (n : ℝ)}
  mul_mem' {g h} hg hh i j := by
    obtain ⟨a0, ha0⟩ := hg i 0
    obtain ⟨a1, ha1⟩ := hg i 1
    obtain ⟨b0, hb0⟩ := hh 0 j
    obtain ⟨b1, hb1⟩ := hh 1 j
    refine ⟨a0 * b0 + a1 * b1, ?_⟩
    change (g.1 * h.1) i j = _
    simp only [Matrix.mul_apply, Fin.sum_univ_two, ha0, ha1, hb0, hb1]
    push_cast
    ring
  one_mem' i j := by
    fin_cases i <;> fin_cases j
    · exact ⟨1, by simp⟩
    · exact ⟨0, by simp⟩
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩
  inv_mem' {g} hg i j := by
    obtain ⟨a, ha⟩ := hg 0 0
    obtain ⟨b, hb⟩ := hg 0 1
    obtain ⟨c, hc⟩ := hg 1 0
    obtain ⟨d, hd⟩ := hg 1 1
    have hinv : g⁻¹.1 = !![g.1 1 1, -g.1 0 1; -g.1 1 0, g.1 0 0] := by
      simp [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
    rw [hinv]
    fin_cases i <;> fin_cases j
    · exact ⟨d, by simpa using hd⟩
    · exact ⟨-b, by simp [hb]⟩
    · exact ⟨-c, by simp [hc]⟩
    · exact ⟨a, by simpa using ha⟩

/-- Upper-triangular affine element `[[a, b], [0, a⁻¹]]` in `SL(2, ℝ)` fixing `∞`. -/
noncomputable def affineElem (a b : ℝ) (ha : 0 < a) : Matrix.SpecialLinearGroup (Fin 2) ℝ :=
  ⟨!![a, b; 0, a⁻¹], by simp [Matrix.det_fin_two, mul_inv_cancel₀ (ne_of_gt ha)]⟩

/-- Conjugate `P Γ P⁻¹` of a subgroup `Γ ≤ SL(2, ℝ)` by `P ∈ SL(2, ℝ)`. -/
def conjSubgroup (P : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)) :
    Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ) where
  carrier := {g | P⁻¹ * g * P ∈ Γ}
  mul_mem' {g h} hg hh := by
    change P⁻¹ * (g * h) * P ∈ Γ
    have hmul : P⁻¹ * (g * h) * P = (P⁻¹ * g * P) * (P⁻¹ * h * P) := by group
    rw [hmul]
    exact Γ.mul_mem hg hh
  one_mem' := by
    change P⁻¹ * 1 * P ∈ Γ
    have hone : P⁻¹ * 1 * P = 1 := by group
    rw [hone]
    exact Γ.one_mem
  inv_mem' {g} hg := by
    change P⁻¹ * g⁻¹ * P ∈ Γ
    have hinv : P⁻¹ * g⁻¹ * P = (P⁻¹ * g * P)⁻¹ := by group
    rw [hinv]
    exact Γ.inv_mem hg

/-- Orbifold Euler characteristic defect `Area / (2π)` of a Fuchsian signature `(g; m; s)`. -/
def orbifoldDefect (g s : ℕ) (m : List ℕ) : ℚ :=
  (2 * (g : ℚ) - 2 + (s : ℚ)) + (m.map (fun k => (1 : ℚ) - 1 / (k : ℚ))).sum

/-- Validity of a non-cocompact Fuchsian signature `(g; m; s)` (`s ≥ 1` cusps, orders `≥ 2`). -/
def IsValidNonCocompactSig (g s : ℕ) (m : List ℕ) : Prop :=
  1 ≤ s ∧ (∀ k ∈ m, 2 ≤ k) ∧ 0 < orbifoldDefect g s m

/--
Structural obstructions to a finite/discrete classification of maximal non-cocompact
Fuchsian lattices with cusp `∞`:
1. Shimizu's lemma: in any discrete `Γ ≤ SL(2, ℝ)` containing `transMat lam` (`lam > 0`),
   every `g ∈ Γ` with `g 1 0 ≠ 0` satisfies `1 ≤ |g 1 0| * lam`.
2. Maximality of `SL(2, ℤ)`: `sl2Z` has cusp `∞` and is a maximal discrete subgroup of `SL(2, ℝ)`.
3. Continuum of distinct maximal lattices fixing `∞`: both the varying-width family
   `P_{a,0} SL(2, ℤ) P_{a,0}⁻¹` (`a > 0`) and the fixed-width-`1` family
   `P_{1,b} SL(2, ℤ) P_{1,b}⁻¹` (`0 ≤ b < 1`) consist of pairwise distinct maximal discrete
   subgroups of `SL(2, ℝ)` with cusp `∞`.
4. Siegel's minimum covolume (`1/6`, attained at `(0; 2, 3; 1)`) and Singerman's signature
   obstruction: among Hecke triangle signatures `(0; 2, q; 1)` (`q ≥ 3`), a proper
   non-cocompact supergroup signature exists if and only if `q = 6` (index `2` in `(0; 2, 3; 1)`).
-/
theorem main :
    (∀ (Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)) (lam : ℝ),
      IsDiscreteSL2 Γ → 0 < lam → transMat lam ∈ Γ →
      ∀ g ∈ Γ, g.1 1 0 ≠ 0 → 1 ≤ |g.1 1 0| * lam) ∧
    (HasCuspInfty sl2Z ∧ IsMaximalDiscreteSL2 sl2Z) ∧
    ((∀ (a : ℝ) (ha : 0 < a),
        HasCuspInfty (conjSubgroup (affineElem a 0 ha) sl2Z) ∧
        IsMaximalDiscreteSL2 (conjSubgroup (affineElem a 0 ha) sl2Z)) ∧
     (∀ (a1 a2 : ℝ) (h1 : 0 < a1) (h2 : 0 < a2),
        conjSubgroup (affineElem a1 0 h1) sl2Z = conjSubgroup (affineElem a2 0 h2) sl2Z →
        a1 = a2)) ∧
    ((∀ b : ℝ,
        transMat 1 ∈ conjSubgroup (affineElem 1 b zero_lt_one) sl2Z ∧
        IsMaximalDiscreteSL2 (conjSubgroup (affineElem 1 b zero_lt_one) sl2Z)) ∧
     (∀ b1 b2 : ℝ, 0 ≤ b1 → b1 < 1 → 0 ≤ b2 → b2 < 1 →
        conjSubgroup (affineElem 1 b1 zero_lt_one) sl2Z =
          conjSubgroup (affineElem 1 b2 zero_lt_one) sl2Z →
        b1 = b2)) ∧
    ((∀ g s m, IsValidNonCocompactSig g s m → (1 : ℚ) / 6 ≤ orbifoldDefect g s m) ∧
     (IsValidNonCocompactSig 0 1 [2, 3] ∧ orbifoldDefect 0 1 [2, 3] = 1 / 6) ∧
     (∀ q : ℕ, 3 ≤ q →
        IsValidNonCocompactSig 0 1 [2, q] ∧
        ((∃ (d g' s' : ℕ) (m' : List ℕ),
            2 ≤ d ∧ IsValidNonCocompactSig g' s' m' ∧
            (d : ℚ) * orbifoldDefect g' s' m' = orbifoldDefect 0 1 [2, q]) ↔ q = 6))) := by
  sorry

end OMA.S_mo_145385
