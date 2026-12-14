import OMAReductions.R_mo_373935_R1
import Mathlib

/- Credit: @bigdegenenergy -/

open scoped BigOperators

private abbrev Vec (m : ℕ) := Fin m → ZMod 3

private theorem card_vec (m : ℕ) : Fintype.card (Vec m) = 3 ^ m := by
  simp [Vec, ZMod.card]

private def dotF (m : ℕ) (u v : Vec m) : ZMod 3 := ∑ i, u i * v i

-- Deleting a coordinate with nonzero coefficient gives a bijection on the fibre.
private theorem card_dot_nonzero (m : ℕ) (hm : 0 < m) (u : Vec m) (hu : u ≠ 0)
    (c : ZMod 3) : Fintype.card {v : Vec m // dotF m u v = c} = 3 ^ (m - 1) := by
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  cases m with
  | zero => omega
  | succ k =>
    obtain ⟨i, hi⟩ : ∃ i, u i ≠ 0 := by
      by_contra! h
      exact hu (funext h)
    let rest (w : Vec k) : ZMod 3 := ∑ j : Fin k, u (i.succAbove j) * w j
    let value (w : Vec k) : ZMod 3 := (c - rest w) / u i
    have split (v : Vec (k + 1)) :
        dotF (k + 1) u v = u i * v i + rest (Fin.removeNth i v) :=
      Fin.sum_univ_succAbove (fun j => u j * v j) i
    have solve (w : Vec k) : u i * value w + rest w = c := by
      dsimp [value]
      rw [mul_comm (u i), div_mul_cancel₀ _ hi, sub_add_cancel]
    let E : {v : Vec (k + 1) // dotF (k + 1) u v = c} ≃ Vec k :=
      { toFun := fun v => Fin.removeNth i v.val
        invFun := fun w => ⟨Fin.insertNth i (value w) w, by
          rw [split, Fin.insertNth_apply_same]
          simpa [Fin.removeNth, Fin.insertNth_apply_succAbove] using solve w⟩
        left_inv := by
          intro v
          apply Subtype.ext
          change Fin.insertNth i (value (Fin.removeNth i v.val)) (Fin.removeNth i v.val) = v.val
          have hv := v.property
          rw [split] at hv
          have he : value (Fin.removeNth i v.val) = v.val i := by
            apply mul_left_cancel₀ hi
            exact add_right_cancel ((solve (Fin.removeNth i v.val)).trans hv.symm)
          rw [he, Fin.insertNth_self_removeNth]
        right_inv := by
          intro w
          funext j
          exact Fin.insertNth_apply_succAbove (α := fun _ => ZMod 3) i (value w) w j }
    exact (Fintype.card_congr E).trans (card_vec k)

private theorem card_dot_zero (m : ℕ) (c : ZMod 3) :
    Fintype.card {v : Vec m // dotF m 0 v = c} = if c = 0 then 3 ^ m else 0 := by
  rw [Fintype.card_subtype]
  simp only [dotF, Pi.zero_apply, zero_mul, Finset.sum_const_zero]
  by_cases hc : c = 0
  · simp [hc]
  · simp [hc, Ne.symm hc]

private theorem card_pairs (m : ℕ) (hm : 0 < m) (c : ZMod 3) :
    Fintype.card (Σ u : Vec m, {v : Vec m // dotF m u v = c}) =
      (3 ^ m - 1) * 3 ^ (m - 1) + (if c = 0 then 3 ^ m else 0) := by
  classical
  rw [Fintype.card_sigma, ← Finset.sum_erase_add _ _ (Finset.mem_univ (0 : Vec m)),
    card_dot_zero]
  congr 1
  calc
    _ = ∑ _u ∈ (Finset.univ : Finset (Vec m)).erase 0, 3 ^ (m - 1) := by
      apply Finset.sum_congr rfl
      intro u hu
      exact card_dot_nonzero m hm u (Finset.ne_of_mem_erase hu) c
    _ = _ := by
      simp [Finset.card_erase_of_mem]

theorem OMA.solution : OMA.R_mo_373935_R1.H1 := by
  classical
  intro n m e hm c
  have hn : m + m = n := by simpa using Fintype.card_congr e
  let E : (Fin n → ZMod 3) ≃ Vec m × Vec m :=
    (Equiv.arrowCongr e.symm (Equiv.refl (ZMod 3))).trans (Fin.appendEquiv m m).symm
  have hE (x : Fin n → ZMod 3) :
      dotF m (E x).1 (E x).2 =
        ∑ i : Fin m, x (e (Fin.castAdd m i)) * x (e (Fin.natAdd m i)) := by
    rfl
  let F : {x : Fin n → ZMod 3 //
        (∑ i : Fin m, x (e (Fin.castAdd m i)) * x (e (Fin.natAdd m i))) = c} ≃
        Σ u : Vec m, {v : Vec m // dotF m u v = c} :=
    (E.subtypeEquiv (fun x => by rw [hE])).trans
      (Equiv.subtypeProdEquivSigmaSubtype (fun u v : Vec m => dotF m u v = c))
  have hcount := Fintype.card_congr F
  rw [Fintype.card_subtype, card_pairs m hm] at hcount
  rw [hcount]
  have hp : 1 ≤ (3 : ℕ) ^ m := Nat.succ_le_of_lt (by positivity)
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hp]
  push_cast
  have hboth : n - 1 = m + (m - 1) := by omega
  have hsucc : (3 : ℝ) ^ m = 3 * (3 : ℝ) ^ (m - 1) := by
    conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ, mul_comm]
  rw [hboth, pow_add]
  by_cases hc : c = 0
  · simp only [hc, if_true]
    nth_rw 2 [hsucc]
    ring
  · simp [hc]
    ring
