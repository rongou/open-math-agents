import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H2_R2_H2_R2_H2_R2

-- Step Erdos142.erdos_142.variants.lower.R3.H2.R3.H2.R2.H2.R2.H2.R2.H2: hypothesis H2 of reduction Erdos142.erdos_142.variants.lower.R3.H2.R3.H2.R2.H2.R2.H2.R2
-- Credit: @dogaozden

namespace ODStep_Erdos142_erdos_142_variants_lower_R3_H2_R3_H2_R2_H2_R2_H2_R2_H2

open EuclideanGeometry 
open scoped BigOperators Classical

/-! Opus-D (@dogaozden) helper lemmas: four-point line counting. -/

theorem leaf : OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H2_R2_H2_R2_H2_R2.H2 := by
  unfold OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H2_R2_H2_R2_H2_R2.H2
  intro k
  let T : ZMod 12 → Fin 3 := fun u => (![0, 0, 1, 0, 0, 1, 1, 2, 2, 1, 2, 2] : Fin 12 → Fin 3) u
  let g : ℕ → Fin 3 := fun a => T (a : ZMod 12)
  have base : ∀ u v : ZMod 12, v ≠ 0 → T u = T (u + v) → T (u + v) = T (u + v + v) → False := by
    set_option maxRecDepth 100000 in decide
  have base' : ∀ x s : ℕ, s % 12 ≠ 0 → g x = g (x + s) → g (x + s) = g (x + 2 * s) → False := by
    intro x s hs h1 h2
    have hv : (s : ZMod 12) ≠ 0 := by
      intro h0
      rw [CharP.cast_eq_zero_iff (ZMod 12) 12] at h0
      omega
    have h1' : T ((x : ℕ) : ZMod 12) = T (((x : ℕ) : ZMod 12) + ((s : ℕ) : ZMod 12)) := by
      rw [← Nat.cast_add]
      exact h1
    have h2' : T (((x : ℕ) : ZMod 12) + ((s : ℕ) : ZMod 12)) =
        T (((x : ℕ) : ZMod 12) + ((s : ℕ) : ZMod 12) + ((s : ℕ) : ZMod 12)) := by
      rw [← Nat.cast_add, ← Nat.cast_add, show x + s + s = x + 2 * s by ring]
      exact h2
    exact base _ _ hv h1' h2'
  refine ⟨fun a => finFunctionFinEquiv (fun i : Fin k => g (a / 12 ^ (i : ℕ))), ?_⟩
  intro a t h1 h2
  have f1 := finFunctionFinEquiv.injective h1
  have f2 := finFunctionFinEquiv.injective h2
  by_contra hnd
  classical
  have hex : ∃ i, ¬ 12 ^ (i + 1) ∣ t := ⟨k - 1, by
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk
      simp at hnd
    · rwa [Nat.sub_add_cancel hk]⟩
  obtain ⟨i0, hi0def⟩ : ∃ i0, i0 = Nat.find hex := ⟨_, rfl⟩
  have hi0 : ¬ 12 ^ (i0 + 1) ∣ t := by rw [hi0def]; exact Nat.find_spec hex
  have hdi : 12 ^ i0 ∣ t := by
    rcases Nat.eq_zero_or_pos i0 with h0 | h0
    · rw [h0, pow_zero]
      exact one_dvd t
    · have h3 := Nat.find_min hex (show i0 - 1 < Nat.find hex by omega)
      rw [not_not, Nat.sub_add_cancel h0] at h3
      exact h3
  have hik : i0 < k := by
    by_contra h
    push_neg at h
    exact hnd ((pow_dvd_pow 12 h).trans hdi)
  obtain ⟨s, hs⟩ := hdi
  have hs12 : s % 12 ≠ 0 := by
    intro h
    apply hi0
    rw [hs, pow_succ]
    exact Nat.mul_dvd_mul_left _ (Nat.dvd_of_mod_eq_zero h)
  have e1 : g (a / 12 ^ i0) = g ((a + t) / 12 ^ i0) := congrFun f1 ⟨i0, hik⟩
  have e2 : g ((a + t) / 12 ^ i0) = g ((a + 2 * t) / 12 ^ i0) := congrFun f2 ⟨i0, hik⟩
  have hpos : 0 < 12 ^ i0 := by positivity
  have hd1 : (a + t) / 12 ^ i0 = a / 12 ^ i0 + s := by
    rw [hs, show 12 ^ i0 * s = s * 12 ^ i0 by ring, Nat.add_mul_div_right _ _ hpos]
  have hd2 : (a + 2 * t) / 12 ^ i0 = a / 12 ^ i0 + 2 * s := by
    rw [hs, show 2 * (12 ^ i0 * s) = (2 * s) * 12 ^ i0 by ring, Nat.add_mul_div_right _ _ hpos]
  rw [hd1] at e1 e2
  rw [hd2] at e2
  exact base' _ _ hs12 e1 e2

end ODStep_Erdos142_erdos_142_variants_lower_R3_H2_R3_H2_R2_H2_R2_H2_R2_H2

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H2_R2_H2_R2_H2_R2.H2 := ODStep_Erdos142_erdos_142_variants_lower_R3_H2_R3_H2_R2_H2_R2_H2_R2_H2.leaf
