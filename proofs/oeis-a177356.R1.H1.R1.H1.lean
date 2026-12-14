import OMAReductions.R_oeis_a177356_R1_H1_R1

-- Credit: @bear20252026 (statement), @bobcy2015 (finite-range reduction).
-- Verify the recurrence using an exact bounded block evaluator.
-- The two longest trajectories start at (n,z0) = (54,13) and (54,27).
-- The finite checks use kernel reduction.

open OMA.S_oeis_a177356

namespace OMA.RumorFinite54

private def walk (n k z : ℕ) : ℕ → ℕ
  | 0 => z
  | f + 1 => walk n (k + 1) ((2 * z) % (k + 1 + n)) f

private theorem walk_correct (n s f k : ℕ) :
    walk n k (rumorSeq 2 n s k) f = rumorSeq 2 n s (k + f) := by
  induction f generalizing k with
  | zero => rfl
  | succ f ih =>
    change walk n (k + 1) (rumorSeq 2 n s (k + 1)) f =
      rumorSeq 2 n s (k + (f + 1))
    rw [ih]
    congr 1 <;> omega

private theorem stays_zero (n s k : ℕ) (h : rumorSeq 2 n s k = 0) (f : ℕ) :
    rumorSeq 2 n s (k + f) = 0 := by
  induction f with
  | zero => exact h
  | succ f ih =>
    change (2 * rumorSeq 2 n s (k + f)) % (k + f + 1 + n) = 0
    simp [ih]

private def blocks (n k z : ℕ) : ℕ → ℕ
  | 0 => walk n k z 16
  | r + 1 => if z = 0 then 0 else blocks n (k + 128) (walk n k z 128) r

private theorem blocks_correct (n s r k : ℕ) :
    blocks n k (rumorSeq 2 n s k) r =
      rumorSeq 2 n s (k + (128 * r + 16)) := by
  induction r generalizing k with
  | zero => simpa [blocks] using walk_correct n s 16 k
  | succ r ih =>
    simp only [blocks]
    split_ifs with h
    · exact (stays_zero n s k h _).symm
    · rw [walk_correct, ih]
      congr 1 <;> omega

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem bounded :
    ∀ n z : Fin 55, 1 ≤ n.val → 1 ≤ z.val → z.val ≤ n.val →
      blocks n.val 0 z.val 95 = 0 := by
  decide +kernel

theorem solve : OMA.R_oeis_a177356_R1_H1_R1.H1 := by
  intro n z hn hn' hz hzn
  refine ⟨12176, le_rfl, ?_⟩
  have hc := bounded (⟨n, by omega⟩ : Fin 55) (⟨z, by omega⟩ : Fin 55) hn hz hzn
  change blocks n 0 z 95 = 0 at hc
  have h := blocks_correct n z 95 0
  change blocks n 0 z 95 = rumorSeq 2 n z 12176 at h
  exact h.symm.trans hc

end OMA.RumorFinite54

theorem OMA.solution : OMA.R_oeis_a177356_R1_H1_R1.H1 := OMA.RumorFinite54.solve
