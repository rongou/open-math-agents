import OMAReductions.R_mo_188657_R1
import Mathlib

/-!
Step mo-188657.R1.H2: in a uniquely geodesic metric space, an isometry `f` with `f ∘ f = id`
has a fixed point.

Proof. Take any point `x` and let `γ` be the unique geodesic from `x` to `f x`, of length `d`.
The path `t ↦ f (γ (d - t))` is again an isometric path from `f (f x) = x` to `f x`, so by
uniqueness it equals `γ`. At the midpoint `t = d / 2` this says `f (γ (d / 2)) = γ (d / 2)`.
-/

theorem OMA.solution : OMA.R_mo_188657_R1.H2 := by
  intro X _ _ g f hf h2
  obtain ⟨x⟩ := ‹Nonempty X›
  have hd0 : 0 ≤ dist x (f x) := dist_nonneg
  obtain ⟨γ, ⟨iso, a, b⟩, uniq⟩ := g x (f x)
  have hff : f (f x) = x := by simpa using congrFun h2 x
  let rev : Set.Icc (0 : ℝ) (dist x (f x)) → Set.Icc (0 : ℝ) (dist x (f x)) :=
    fun t => ⟨dist x (f x) - t, by linarith [t.2.2], by linarith [t.2.1]⟩
  have hrev : Isometry rev := by
    refine Isometry.of_dist_eq fun s t => ?_
    rw [Subtype.dist_eq, Subtype.dist_eq, Real.dist_eq, Real.dist_eq, abs_sub_comm]
    congr 1
    simp [rev]
  have h0 : rev ⟨0, le_rfl, hd0⟩ = ⟨dist x (f x), hd0, le_rfl⟩ := Subtype.ext (by simp [rev])
  have hd' : rev ⟨dist x (f x), hd0, le_rfl⟩ = ⟨0, le_rfl, hd0⟩ := Subtype.ext (by simp [rev])
  have hγ' : f ∘ γ ∘ rev = γ := by
    apply uniq
    refine ⟨hf.comp (iso.comp hrev), ?_, ?_⟩
    · show f (γ (rev ⟨0, le_rfl, hd0⟩)) = x
      rw [h0, b, hff]
    · show f (γ (rev ⟨dist x (f x), hd0, le_rfl⟩)) = f x
      rw [hd', a]
  let m : Set.Icc (0 : ℝ) (dist x (f x)) := ⟨dist x (f x) / 2, by linarith, by linarith⟩
  have hm : rev m = m := Subtype.ext (by show dist x (f x) - dist x (f x) / 2 = dist x (f x) / 2; ring)
  exact ⟨γ m, by simpa [hm] using congrFun hγ' m⟩
