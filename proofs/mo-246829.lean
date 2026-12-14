import OMAStatements.S_mo_246829
import Mathlib

namespace OMA.Helpers.Mo246829
open OMA.S_mo_246829

theorem cone_univ {n : ℕ} [NeZero n] (p : ZMod n → ZMod n) (r : ZMod n → Bool)
    (θ : ZMod n → ℝ) (i : ZMod n) (h : ∀ j, Vertex p r i j) :
    ConeAngle p r θ i = ∑ j, θ j := by
  classical
  unfold ConeAngle
  convert (rfl : ∑ j ∈ Finset.univ.filter (Vertex p r i), θ j = _) using 1
  rw [Finset.filter_true_of_mem (fun j _ => h j)]

theorem cone_lt {n : ℕ} [NeZero n] (p : ZMod n → ZMod n) (r : ZMod n → Bool)
    (θ : ZMod n → ℝ) (hθ : ∀ i, 0 < θ i) (i j : ZMod n) (hj : ¬ Vertex p r i j) :
    ConeAngle p r θ i < ∑ j, θ j := by
  classical
  unfold ConeAngle
  convert Finset.sum_lt_sum_of_subset (Finset.filter_subset (Vertex p r i) Finset.univ)
    (Finset.mem_univ j) (by simp [hj]) (hθ j) (fun k _ _ => (hθ k).le) using 2

end OMA.Helpers.Mo246829

open OMA.Helpers.Mo246829 OMA.S_mo_246829 in
theorem OMA.solution : type_of% @OMA.S_mo_246829.main := by
  intro g _ θ hθ hsum
  have hg : 0 < g := Nat.pos_of_ne_zero (NeZero.ne g)
  refine ⟨fun p r _ _ _ => ⟨fun h i j => ?_, fun h i => ?_⟩, ?_⟩
  · by_contra hij
    have := cone_lt p r θ hθ i j hij
    rw [h i, hsum] at this
    exact lt_irrefl _ this
  · rw [cone_univ p r θ i (h i), hsum]
  · set c : ZMod (4 * g) := ((2 * g : ℕ) : ZMod (4 * g)) with hc
    have hcc : c + c = 0 := by
      rw [hc, ← Nat.cast_add, show 2 * g + 2 * g = 4 * g by ring, ZMod.natCast_self]
    have hc1 : (c + 1) * (c + 1) = 1 := by
      have : (c + 1) * (c + 1) = (((4 * g * (g + 1) + 1 : ℕ)) : ZMod (4 * g)) := by
        rw [hc]; push_cast; ring
      rw [this, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add, Nat.cast_one]
    have hc0 : c ≠ 0 := by
      rw [hc, Ne, ZMod.natCast_eq_zero_iff]
      intro hd
      have := Nat.le_of_dvd (by omega) hd
      omega
    refine ⟨fun i => i + c, fun i => by simp [add_assoc, hcc], fun i h => hc0 ?_,
      fun i => ?_, fun i => ?_⟩
    · have := congrArg (fun x => x - i) h; simpa using this
    · simp only [add_sub_cancel_left, hc, ZMod.val_natCast]
      exact Nat.mod_eq_of_lt (by omega)
    · apply cone_univ _ _ θ i _ |>.trans hsum
      intro j
      have step : ∀ k : ZMod (4 * g), Vertex (fun i => i + c) (fun _ => true) k (k + (c + 1)) :=
        fun k => Relation.EqvGen.rel _ _ ⟨k, Or.inl ⟨rfl, by simp [add_assoc]⟩⟩
      have iter : ∀ m : ℕ, Vertex (fun i => i + c) (fun _ => true) i (i + m * (c + 1)) := by
        intro m
        induction m with
        | zero =>
          simp only [Nat.cast_zero, zero_mul, add_zero]
          exact Relation.EqvGen.refl i
        | succ m ih =>
          have e : i + ((m + 1 : ℕ) : ZMod (4 * g)) * (c + 1) = (i + m * (c + 1)) + (c + 1) := by
            push_cast; ring
          rw [e]
          exact Relation.EqvGen.trans _ _ _ ih (step _)
      have hm := iter ((j - i) * (c + 1)).val
      rw [ZMod.natCast_zmod_val, mul_assoc, hc1, mul_one, add_sub_cancel] at hm
      exact hm
