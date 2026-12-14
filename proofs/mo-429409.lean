import OMAStatements.S_mo_429409
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_429409.main := by
  intro mulM detM idM negIdM powM decode84 encodeVec act84 applyWord pairEdge vertexStep iterStep
  let words : List (List Bool) := [
      
[true],
      [false, true, false, true, false, false, true, false, false],
      [true, false, false, true, false, false, true, false],
      [true, false, false, true, false, true, false],
      [false, false, true, false, true],
      [true, false, true, false, true, false, false, true, false, false, true],
      [],
      [false, false, true, false, true, false, false, true, false],
      [true, false, true],
      [false, true, false, false],
      [false, true, false, false, true, false, false],
      [false, false],
      [true, false, true, false, true, false, false, true, false, false, true, false],
      [false, true, false, true],
      [true, false, true, false, false, true],
      [true, false, true, false, true, false, false, true],
      [false, false, true, false, false, true],
      [true, false, false, true, false, true, false, false, true, false, true],
      [false, false, true, false, true, false, false, true, false, true],
      [false, true, false, true, false, false, true, false, false, true],
      [true, false, false, true, false, true, false, false, true, false],
      [true, false, false, true],
      [false, true, false, true, false, true],
      [false, true, false, true, false, false],
      [false],
      [true, false, true, false, true, false, true, false, false, true],
      [false, true, false, false, true, false, true, false],
      [true, false, true, false, true, false, true, false],
      [true, false, true, false, false, true, false, false, true],
      [false, true, false, false, true, false, true, false, true, false, true],
      [true, false, false],
      [true, false],
      [true, false, false, true, false, false, true, false, true],
      [false, false, true, false, false],
      [false, true, false, false, true, false, true, false, true, false],
      [false, false, true, false, true, false, false, true],
      [true, false, true, false, true, false, true, false, false, true, false],
      [false, false, true, false, true, false],
      [false, true, false, true, false, true, false],
      [true, false, true, false, true],
      [false, true, false, false, true, false, true, false, false, true],
      [false, true, false, false, true, false, true],
      [false, false, true, false, true, false, false],
      [false, true, false, true, false],
      [false, true, false, false, true],
      [true, false, false, true, false, true, false, true],
      [true, false, true, false, true, false, false],
      [true, false, true, false, false, true, false, false],
      [false, true, false, false, true, false],
      [false, true, false, true, false, false, true, false, true],
      [false, false, true, false, false, true, false],
      [false, true, false, false, true, false, true, false, false, true, false],
      [true, false, true, false, true, false, false, true, false, true],
      [true, false, false, true, false, true, false, false, true],
      [false, true, false, true, false, false, true, false],
      [false, true, false, true, false, false, true, false, false, true, false],
      [false, true, false, true, false, false, true],
      [false, true, false, false, true, false, false, true],
      [false, false, true, false],
      [true, false, true, false, false],
      [false, false, true, false, false, true, false, false],
      [false, true, false, false, true, false, true, false, false],
      [true, false, false, true, false, true, false, false],
      [true, false, false, true, false],
      [true, false, false, true, false, true, false, true, false],
      [true, false, true, false, true, false, true],
      [true, false, false, true, false, true],
      [false, true, false, true, false, true, false, false],
      [true, false, true, false, false, true, false],
      [false, true],
      [false, false, true],
      [true, false, true, false, true, false, false, true, false, false],
      [false, true, false],
      [false, true, false, false, true, false, true, false, true],
      [true, false, true, false],
      [true, false, true, false, true, false, false, true, false],
      [true, false, true, false, true, false],
      [true, false, false, true, false, false],
      [true, false, false, true, false, false, true],
      [false, true, false, false, true, false, false, true, false],
      [true, false, false, true, false, true, false, false, true, false, false],
      [false, true, false, true, false, true, false, true],
      [true, false, true, false, true, false, true, false, false],
      [false, true, false, false, true, false, true, false, false, true, false, false]]
  refine ⟨⟨(0, 12, 1, 0), (2, 2, 5, 12), ?_⟩, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hw : ∀ idx : Fin 84, applyWord (0, 12, 1, 0) (2, 2, 5, 12) (words.getD idx.1 []) ⟨6, by omega⟩ = idx := by
      decide +kernel
    refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel,
      fun idx => ⟨_, hw idx⟩, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · intro A e op hassoc hcomm hid x y z hx hy hz hxyz
    have : Std.Associative op := ⟨hassoc⟩
    have : Std.Commutative op := ⟨hcomm⟩
    have hr : ∀ a, op a e = a := fun a => (hcomm a e).trans (hid a)
    have h1 : op x y = e := by
      have t7 : op (op (op x y) z) (op (op (op x y) z) (op (op (op x y) z) (op (op (op x y) z)
          (op (op (op x y) z) (op (op (op x y) z) (op (op x y) z)))))) = e := by
        simp only [hxyz, hid]
      have hac : op (op (op x y) z) (op (op (op x y) z) (op (op (op x y) z) (op (op (op x y) z)
          (op (op (op x y) z) (op (op (op x y) z) (op (op x y) z)))))) =
          op (op x y) (op (op (op x x) (op (op x x) (op x x)))
            (op (op (op (op y y) y) (op (op y y) y)) (op (op (op (op (op (op z z) z) z) z) z) z))) := by
        ac_rfl
      rw [hac, hx, hy, hz, hid, hid, hid, hr, hr] at t7
      exact t7
    have h2 : x = op y y := by
      have : op x (op (op y y) y) = op (op x y) (op y y) := by ac_rfl
      rw [hy, hr, h1, hid] at this
      exact this
    have h3 : y = e := by
      have : op (op y y) (op y y) = op (op (op y y) y) y := by ac_rfl
      rw [← h2, hx, h1, hid] at this
      exact this.symm
    have h4 : x = e := by rw [h2, h3, hid]
    refine ⟨h4, h3, ?_⟩
    rw [h4, h3, hid, hid] at hxyz
    exact hxyz
  · intro pi s; refine ⟨by omega, by omega, by omega⟩
  · decide
  · have h : ∀ v : Fin 8, iterStep 8 v = v ∧ ∀ k, k < 8 → 1 ≤ k → iterStep k v ≠ v := by decide
    intro v
    exact ⟨(h v).1, fun k h1 h2 => (h v).2 k h2 h1⟩
  · decide
  · decide
