import OMAStatements.S_mo_383304
import Mathlib

open Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_383304.main := by
  intro G _ _ _
  have key : ∀ a : ℕ → ℕ → G, Tendsto a atTop (𝓝 0) ↔
      ∀ k, (Function.support (fun n => a n k)).Finite := by
    intro a
    rw [tendsto_pi_nhds]
    refine forall_congr' fun k => ?_
    rw [Pi.zero_apply, nhds_discrete, tendsto_pure, ← Nat.cofinite_eq_atTop,
      Filter.eventually_cofinite]
    rfl
  have fs : ∀ (f : ℕ → ℕ →₀ G) (k : ℕ), (Function.support (fun n => f k n)).Finite := by
    intro f k
    have h := (f k).hasFiniteSupport
    rw [Function.HasFiniteSupport] at h
    exact h
  refine ⟨{ toFun := fun a k => Finsupp.ofSupportFinite (fun n => a.1 n k) ((key a.1).1 a.2 k)
            invFun := fun f => ⟨fun n k => f k n, (key _).2 (fs f)⟩
            left_inv := ?_
            right_inv := ?_
            map_add' := ?_ }⟩
  · intro a
    apply Subtype.ext
    funext n k
    rfl
  · intro f
    funext k
    apply Finsupp.ext
    intro n
    rfl
  · intro a b
    funext k
    apply Finsupp.ext
    intro n
    rfl
