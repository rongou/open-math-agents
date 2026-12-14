import OMAStatements.S_mo_232534
import Mathlib

/-!
Idea. Everything is fiberwise linear algebra plus the chain rule.
(1) and (2): `a dt (t, v) = v * a t` is linear in `v`, and the anchor is linear, so the
anchor compatibility for all `v` is the case `v = 1`.
(3) One direction is the chain rule; for the converse test on the coordinate projections
and use uniqueness of derivatives. For forms of degree at least two, all the rows of the
pulled-back argument are multiples `v j * a t` of the same vector: if one of the first two
coefficients vanishes, homogeneity in that row gives zero; otherwise rescale the two rows
crosswise to make them equal and use the alternating property.
(4) Product rule; the double sum vanishes because the summand is antisymmetric.
(5) A finite case check for the structure constants, and explicit derivatives of the
circular path; anchor compatibility then follows from (2).
-/

open OMA.S_mo_232534 in
theorem OMA.solution : type_of% @OMA.S_mo_232534.main := by
  have P2 : ∀ (n r : ℕ) (ρ : (Fin n → ℝ) → Fin n → Fin r → ℝ)
      (γ γ' : Fin n → ℝ) (a : ℝ → Fin r → ℝ) (t : ℝ),
      IsAnchorCompatible ρ γ γ' (pathBundleMorphism a) t ↔ IsAPathAt ρ γ γ' a t := by
    intro n r ρ γ γ' a t
    constructor
    · intro h
      have h1 : anchorEval ρ γ (pathBundleMorphism a t 1) = fun i => 1 * γ' i := h 1
      have h2 : pathBundleMorphism a t 1 = a t := funext fun α => one_mul (a t α)
      rw [h2] at h1
      show anchorEval ρ γ (a t) = γ'
      rw [h1]
      exact funext fun i => one_mul (γ' i)
    · intro h
      have h' : anchorEval ρ γ (a t) = γ' := h
      show ∀ v : ℝ, anchorEval ρ γ (pathBundleMorphism a t v) = fun i => v * γ' i
      intro v
      rw [← h']
      funext i
      show ∑ α : Fin r, ρ γ i α * (v * a t α) = v * ∑ α : Fin r, ρ γ i α * a t α
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun α _ => by ring
  refine ⟨?_, P2, ?_, ?_, ?_⟩
  · intro r
    refine ⟨?_, ?_, ?_⟩
    · intro a
      show _ ∧ _
      exact ⟨fun t v₁ v₂ => funext fun α => add_mul v₁ v₂ (a t α),
        fun t c v => funext fun α => mul_assoc c v (a t α)⟩
    · exact fun a t => funext fun α => one_mul (a t α)
    · intro Φ hΦ
      have hΦ' : ∀ t c v, Φ t (c * v) = fun α => c * Φ t v α := And.right hΦ
      funext t v α
      have h := congrFun (hΦ' t v 1) α
      rw [mul_one] at h
      exact h.symm
  · intro n r ρ γ γ' a t hγ
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro h f df hf
      have h' : anchorEval ρ (γ t) (a t) = γ' := h
      rw [h']
      exact hf.comp_hasDerivAt t hγ
    · intro H
      show anchorEval ρ (γ t) (a t) = γ'
      funext i
      have h1 : HasDerivAt (fun s => γ s i) (anchorEval ρ (γ t) (a t) i) t :=
        H (fun x => x i) (ContinuousLinearMap.proj i)
          (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ).hasFDerivAt
      exact h1.unique (hasDerivAt_pi.mp hγ i)
    · intro m hm η hη v
      have hsc : ∀ (u : Fin m → Fin r → ℝ) (j : Fin m) (c : ℝ),
          η (Function.update u j (fun α => c * u j α)) = c * η u := And.left hη
      have halt : ∀ (u : Fin m → Fin r → ℝ) (j₁ j₂ : Fin m), j₁ ≠ j₂ → u j₁ = u j₂ →
          η u = 0 := And.right hη
      show η (fun j => pathBundleMorphism a t (v j)) = 0
      obtain ⟨u, hu⟩ : ∃ u : Fin m → Fin r → ℝ,
          u = fun j => pathBundleMorphism a t (v j) := ⟨_, rfl⟩
      rw [← hu]
      have hrow : ∀ j α, u j α = v j * a t α := fun j α => congrFun (congrFun hu j) α
      obtain ⟨j0, j1, h01⟩ : ∃ j0 j1 : Fin m, j0 ≠ j1 :=
        ⟨⟨0, by omega⟩, ⟨1, by omega⟩, fun h => Nat.zero_ne_one (congrArg Fin.val h)⟩
      have hz : ∀ j : Fin m, v j = 0 → η u = 0 := by
        intro j hj
        have e : Function.update u j (fun α => 0 * u j α) = u := by
          funext i
          by_cases hi : i = j
          · rw [hi, Function.update_self]
            funext α
            rw [hrow, hj]
            ring
          · rw [Function.update_of_ne hi]
        have e' := hsc u j 0
        rw [e] at e'
        rw [e', zero_mul]
      by_cases h0 : v j0 = 0
      · exact hz j0 h0
      · by_cases h1 : v j1 = 0
        · exact hz j1 h1
        · have e1 := hsc u j0 (v j1)
          have e2 := hsc (Function.update u j0 (fun α => v j1 * u j0 α)) j1 (v j0)
          have e3 : η (Function.update (Function.update u j0 (fun α => v j1 * u j0 α)) j1
              (fun α => v j0 * Function.update u j0 (fun α => v j1 * u j0 α) j1 α)) = 0 := by
            apply halt _ j0 j1 h01
            rw [Function.update_of_ne h01, Function.update_self, Function.update_self,
              Function.update_of_ne (Ne.symm h01)]
            funext α
            rw [hrow, hrow]
            ring
          rw [e3, e1] at e2
          rcases mul_eq_zero.mp e2.symm with h | h
          · exact absurd h h0
          · rcases mul_eq_zero.mp h with h' | h'
            · exact absurd h' h1
            · exact h'
  · intro r C hC f₁ f₂ f₁' f₂' a a' t h1 h2 ha α
    refine ⟨h2.mul (ha α), h1.mul (ha α), ?_⟩
    have hC' : ∀ α β γ : Fin r, C α β γ = -C α γ β := hC
    have e : ∑ β : Fin r, ∑ γ : Fin r, (f₁ t * a t β) * (f₂ t * a t γ) * C α β γ =
        -∑ β : Fin r, ∑ γ : Fin r, (f₁ t * a t β) * (f₂ t * a t γ) * C α β γ := by
      conv_lhs => rw [Finset.sum_comm]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun γ _ => ?_
      rw [hC' α β γ]
      ring
    have hS : ∑ β : Fin r, ∑ γ : Fin r, (f₁ t * a t β) * (f₂ t * a t γ) * C α β γ = 0 := by
      linarith
    rw [hS]
    show _ = (f₁ t * f₂' - f₂ t * f₁') * a t α
    ring
  · refine ⟨?_, ?_⟩
    · intro α β γ
      fin_cases α <;> fin_cases β <;> fin_cases γ <;> simp [so3Bracket]
    · intro R ω t
      dsimp only
      have hlin : HasDerivAt (fun s => ω * s) (ω * 1) t := (hasDerivAt_id t).const_mul ω
      have hD : HasDerivAt
          (fun s => (![R * Real.cos (ω * s), R * Real.sin (ω * s), 0] : Fin 3 → ℝ))
          ![-(R * ω * Real.sin (ω * t)), R * ω * Real.cos (ω * t), 0] t := by
        rw [hasDerivAt_pi]
        intro i
        fin_cases i
        · show HasDerivAt (fun s => R * Real.cos (ω * s)) (-(R * ω * Real.sin (ω * t))) t
          exact (hlin.cos.const_mul R).congr_deriv (by ring)
        · show HasDerivAt (fun s => R * Real.sin (ω * s)) (R * ω * Real.cos (ω * t)) t
          exact (hlin.sin.const_mul R).congr_deriv (by ring)
        · show HasDerivAt (fun _ => (0 : ℝ)) 0 t
          exact hasDerivAt_const _ _
      have hA : IsAPathAt so3Anchor
          (![R * Real.cos (ω * t), R * Real.sin (ω * t), 0] : Fin 3 → ℝ)
          ![-(R * ω * Real.sin (ω * t)), R * ω * Real.cos (ω * t), 0]
          (fun _ => ![0, 0, ω]) t := by
        show anchorEval so3Anchor
          (![R * Real.cos (ω * t), R * Real.sin (ω * t), 0] : Fin 3 → ℝ)
          (![0, 0, ω] : Fin 3 → ℝ) =
          ![-(R * ω * Real.sin (ω * t)), R * ω * Real.cos (ω * t), 0]
        funext i
        fin_cases i
        · show (∑ α : Fin 3, so3Anchor
              (![R * Real.cos (ω * t), R * Real.sin (ω * t), 0] : Fin 3 → ℝ) 0 α *
              (![0, 0, ω] : Fin 3 → ℝ) α) = -(R * ω * Real.sin (ω * t))
          rw [Fin.sum_univ_three]
          show (0 : ℝ) * 0 + 0 * 0 + -(R * Real.sin (ω * t)) * ω =
            -(R * ω * Real.sin (ω * t))
          ring
        · show (∑ α : Fin 3, so3Anchor
              (![R * Real.cos (ω * t), R * Real.sin (ω * t), 0] : Fin 3 → ℝ) 1 α *
              (![0, 0, ω] : Fin 3 → ℝ) α) = R * ω * Real.cos (ω * t)
          rw [Fin.sum_univ_three]
          show -(0 : ℝ) * 0 + 0 * 0 + R * Real.cos (ω * t) * ω =
            R * ω * Real.cos (ω * t)
          ring
        · show (∑ α : Fin 3, so3Anchor
              (![R * Real.cos (ω * t), R * Real.sin (ω * t), 0] : Fin 3 → ℝ) 2 α *
              (![0, 0, ω] : Fin 3 → ℝ) α) = 0
          rw [Fin.sum_univ_three]
          show R * Real.sin (ω * t) * 0 + -(R * Real.cos (ω * t)) * 0 + 0 * ω = (0 : ℝ)
          ring
      exact ⟨hD, hA, (P2 3 3 so3Anchor _ _ _ t).mpr hA⟩
