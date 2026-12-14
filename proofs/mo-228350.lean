import OMAStatements.S_mo_228350
import Mathlib

/-!
Take D a b f to mean that f is constant on [a, b], and J a b f := (b - a) * min (f a) (2 * f a).
All conditions hold since only the value f a matters, and min k (2 k) = k for k ≥ 0.
Additivity fails for f = 1, g = -1 on [0, 1]: J (f + g) = 0 but J f + J g = 1 - 2 = -1.
-/

theorem OMA.solution : type_of% @OMA.S_mo_228350.main := by
  refine ⟨fun a b f => ∃ k : ℝ, ∀ x ∈ Set.Icc a b, f x = k,
    fun a b f => (b - a) * min (f a) (2 * f a), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b f g hab h
    exact ⟨⟨fun ⟨k, hk⟩ => ⟨k, fun x hx => (h hx).symm.trans (hk x hx)⟩,
      fun ⟨k, hk⟩ => ⟨k, fun x hx => (h hx).trans (hk x hx)⟩⟩, by simp only [h ⟨le_rfl, hab⟩]⟩
  · intro a b k _ hk
    exact ⟨⟨k, fun _ _ => rfl⟩, by simp [min_eq_left (by linarith : k ≤ 2 * k)]⟩
  · intro a a' b' b f h1 _ h3 ⟨k, hk⟩
    exact ⟨k, fun x hx => hk x ⟨h1.trans hx.1, hx.2.trans h3⟩⟩
  · intro a b f g hab _ _ h
    have := h a ⟨le_rfl, hab⟩
    exact mul_le_mul_of_nonneg_left (min_le_min this (by linarith)) (by linarith)
  · intro a b c f hab hbc ⟨k, hk⟩
    simp only [hk a ⟨le_rfl, hab.trans hbc⟩, hk b ⟨hab, hbc⟩]
    ring
  · exact ⟨0, 1, fun _ => 1, fun _ => -1, one_pos, ⟨1, fun _ _ => rfl⟩,
      ⟨-1, fun _ _ => rfl⟩, ⟨0, fun _ _ => by norm_num⟩, by norm_num⟩
