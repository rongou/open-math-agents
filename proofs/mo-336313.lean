import OMAStatements.S_mo_336313
import Mathlib

open Cardinal

namespace OMA336313

theorem mk_padic_le (p : ℕ) [Fact p.Prime] : #(ℚ_[p]) ≤ 𝔠 := by
  have h1 : #(ℚ_[p]) ≤ #(PadicSeq p) :=
    Cardinal.mk_le_of_surjective (f := (Padic.mk : PadicSeq p → ℚ_[p])) Quotient.mk''_surjective
  have h2 : #(PadicSeq p) ≤ #(ℕ → ℚ) := Cardinal.mk_subtype_le _
  have h3 : #(ℕ → ℚ) = 𝔠 := by
    rw [← Cardinal.power_def, Cardinal.mk_eq_aleph0 ℚ, Cardinal.mk_eq_aleph0 ℕ, Cardinal.aleph0_power_aleph0]
  exact h1.trans (h2.trans h3.le)

theorem mk_padic (p : ℕ) [Fact p.Prime] : #(ℚ_[p]) = 𝔠 :=
  le_antisymm (mk_padic_le p) (continuum_le_cardinal_of_nontriviallyNormedField ℚ_[p])

theorem mk_algClosure (p : ℕ) [Fact p.Prime] : #(AlgebraicClosure ℚ_[p]) = 𝔠 := by
  apply le_antisymm
  · have h := Algebra.IsAlgebraic.cardinalMk_le_max ℚ_[p] (AlgebraicClosure ℚ_[p])
    rw [mk_padic, max_eq_left Cardinal.aleph0_le_continuum] at h
    exact h
  · rw [← mk_padic p]
    exact Cardinal.mk_le_of_injective (algebraMap ℚ_[p] (AlgebraicClosure ℚ_[p])).injective

theorem exists_hom (p : ℕ) [Fact p.Prime] : Nonempty (ℚ_[p] →+* ℂ) := by
  have hK : ℵ₀ < #(AlgebraicClosure ℚ_[p]) := by
    rw [mk_algClosure]; exact Cardinal.aleph0_lt_continuum
  have hKL : Nonempty (AlgebraicClosure ℚ_[p] ≃ ℂ) := by
    apply Cardinal.eq.1
    rw [mk_algClosure, Cardinal.mk_complex]
  obtain ⟨e⟩ := IsAlgClosed.ringEquiv_of_equiv_of_charZero hK hKL
  exact ⟨e.toRingHom.comp (algebraMap ℚ_[p] (AlgebraicClosure ℚ_[p]))⟩

theorem submodule_top (W : Submodule ℂ (Fin 2 → ℂ)) (hW : W ≠ ⊥)
    (hU : ∀ v ∈ W, ![v 0 + v 1, v 1] ∈ W) (hL : ∀ v ∈ W, ![v 0, v 0 + v 1] ∈ W) : W = ⊤ := by
  have hU' : ∀ v ∈ W, ![v 1, 0] ∈ W := by
    intro v hv
    have h := W.sub_mem (hU v hv) hv
    have e : ![v 0 + v 1, v 1] - v = ![v 1, 0] := by
      ext i; fin_cases i <;> simp
    rwa [e] at h
  have hL' : ∀ v ∈ W, ![0, v 0] ∈ W := by
    intro v hv
    have h := W.sub_mem (hL v hv) hv
    have e : ![v 0, v 0 + v 1] - v = ![0, v 0] := by
      ext i; fin_cases i <;> simp
    rwa [e] at h
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW
  have key : (![1, 0] : Fin 2 → ℂ) ∈ W ∧ (![0, 1] : Fin 2 → ℂ) ∈ W := by
    by_cases h1 : v 1 = 0
    · have h0 : v 0 ≠ 0 := by
        intro h0
        apply hv0
        ext i; fin_cases i <;> simp [h0, h1]
      have a := W.smul_mem (v 0)⁻¹ (hL' v hv)
      have e : (v 0)⁻¹ • ![0, v 0] = (![0, 1] : Fin 2 → ℂ) := by
        ext i; fin_cases i <;> simp [h0]
      rw [e] at a
      refine ⟨?_, a⟩
      simpa using hU' _ a
    · have a := W.smul_mem (v 1)⁻¹ (hU' v hv)
      have e : (v 1)⁻¹ • ![v 1, 0] = (![1, 0] : Fin 2 → ℂ) := by
        ext i; fin_cases i <;> simp [h1]
      rw [e] at a
      refine ⟨a, ?_⟩
      simpa using hL' _ a
  rw [eq_top_iff]
  intro w _
  have e : w = w 0 • (![1, 0] : Fin 2 → ℂ) + w 1 • (![0, 1] : Fin 2 → ℂ) := by
    ext i; fin_cases i <;> simp
  rw [e]
  exact W.add_mem (W.smul_mem _ key.1) (W.smul_mem _ key.2)

noncomputable def rho (p : ℕ) [Fact p.Prime] (f : ℚ_[p] →+* ℂ) :
    Representation ℂ (Matrix.SpecialLinearGroup (Fin 2) (Padic p)) (Fin 2 → ℂ) where
  toFun g := Matrix.toLin' (Matrix.SpecialLinearGroup.map f g).1
  map_one' := by simp; rfl
  map_mul' g h := by simp [Matrix.toLin'_mul]; rfl

noncomputable def matU (p : ℕ) [Fact p.Prime] : Matrix.SpecialLinearGroup (Fin 2) (Padic p) :=
  ⟨!![1, 1; 0, 1], by simp [Matrix.det_fin_two]⟩

noncomputable def matL (p : ℕ) [Fact p.Prime] : Matrix.SpecialLinearGroup (Fin 2) (Padic p) :=
  ⟨!![1, 0; 1, 1], by simp [Matrix.det_fin_two]⟩

theorem rho_U (p : ℕ) [Fact p.Prime] (f : ℚ_[p] →+* ℂ) (v : Fin 2 → ℂ) :
    rho p f (matU p) v = ![v 0 + v 1, v 1] := by
  ext i
  fin_cases i <;> simp [rho, matU, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem rho_L (p : ℕ) [Fact p.Prime] (f : ℚ_[p] →+* ℂ) (v : Fin 2 → ℂ) :
    rho p f (matL p) v = ![v 0, v 0 + v 1] := by
  ext i
  fin_cases i <;> simp [rho, matL, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem rho_irred (p : ℕ) [Fact p.Prime] (f : ℚ_[p] →+* ℂ) : (rho p f).IsIrreducible := by
  refine { exists_pair_ne := ⟨⊥, ⊤, ?_⟩, eq_bot_or_eq_top := ?_ }
  · intro h
    have h2 : (⊥ : Submodule ℂ (Fin 2 → ℂ)) = ⊤ := congrArg Subrepresentation.toSubmodule h
    exact bot_ne_top h2
  · intro W
    by_cases hW : W.toSubmodule = ⊥
    · left
      exact Subrepresentation.toSubmodule_injective hW
    · right
      apply Subrepresentation.toSubmodule_injective
      refine submodule_top W.toSubmodule hW ?_ ?_
      · intro v hv
        rw [← rho_U p f v]
        exact W.apply_mem_toSubmodule _ hv
      · intro v hv
        rw [← rho_L p f v]
        exact W.apply_mem_toSubmodule _ hv

end OMA336313

theorem OMA.solution : type_of% @OMA.S_mo_336313.main := by
  intro p _
  obtain ⟨f⟩ := OMA336313.exists_hom p
  exact ⟨OMA336313.rho p f, OMA336313.rho_irred p f⟩
