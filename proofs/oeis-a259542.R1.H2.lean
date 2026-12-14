import OMAReductions.R_oeis_a259542_R1

-- Step oeis-a259542.R1.H2: hypothesis H2 of reduction oeis-a259542.R1
-- Credit: @YevhenDiachenko0
-- H2 := Set.InjOn a (Set.Ici 1)

/-!
No term repeats. The candidate set of the greedy rule is never empty, so each new term is the `sInf`
of a nonempty set and hence avoids the current prefix. Prefixes grow by appending, so an earlier term
lies in every later prefix and cannot equal a later term.
-/

namespace OMA.P_oeis_a259542_R1_H2

open OMA.S_oeis_a259542

/-- The candidate set used by the greedy rule at the prefix `p`. -/
def cand (p : List ℕ) : Set ℕ :=
  {m : ℕ | 0 < m ∧ m ∉ p ∧ ∃ k : ℕ, p.getLastD 0 + m = k * (k + 1)}

/-- The candidate set is never empty: take `B * (B + 1) - last` with `B` above every entry. -/
theorem cand_nonempty (p : List ℕ) : (cand p).Nonempty := by
  set B := p.sum + p.getLastD 0 + 1 with hB
  have hBB : B * (B + 1) = B * B + B := by ring
  have hsq : B ≤ B * B := Nat.le_mul_self B
  refine ⟨B * (B + 1) - p.getLastD 0, ?_, ?_, B, ?_⟩
  · omega
  · intro hm
    have h1 := List.le_sum_of_mem hm
    omega
  · omega

theorem cand_spec (p : List ℕ) : sInf (cand p) ∈ cand p := Nat.sInf_mem (cand_nonempty p)

theorem pre_succ (n : ℕ) : pre (n + 1) = pre n ++ [sInf (cand (pre n))] := rfl

theorem last_succ (n : ℕ) : (pre (n + 1)).getLastD 0 = sInf (cand (pre n)) := by
  rw [pre_succ]
  simp

theorem sub_succ (n : ℕ) {x : ℕ} (h : x ∈ pre n) : x ∈ pre (n + 1) := by
  rw [pre_succ]
  exact List.mem_append_left _ h

theorem sub_le {u w : ℕ} (huw : u ≤ w) {x : ℕ} (h : x ∈ pre u) : x ∈ pre w := by
  induction w, huw using Nat.le_induction with
  | base => exact h
  | succ w _ ih => exact sub_succ w ih

theorem last_mem : ∀ n, (pre n).getLastD 0 ∈ pre n
  | 0 => by simp [pre]
  | n + 1 => by
    rw [last_succ, pre_succ]
    simp

theorem lt_case {i j : ℕ} (hi : 1 ≤ i) (hij : i < j) : a i ≠ a j := by
  intro h
  obtain ⟨w, hw⟩ : ∃ w, j - 1 = w + 1 := ⟨j - 2, by omega⟩
  have hiw : i - 1 ≤ w := by omega
  have h1 : a j = sInf (cand (pre w)) := by
    show (pre (j - 1)).getLastD 0 = _
    rw [hw, last_succ]
  have h2 : a i ∈ pre w := sub_le hiw (last_mem (i - 1))
  have h3 := (cand_spec (pre w)).2.1
  apply h3
  rw [← h1, ← h]
  exact h2

end OMA.P_oeis_a259542_R1_H2

theorem OMA.solution : OMA.R_oeis_a259542_R1.H2 := by
  intro i hi j hj h
  rcases lt_trichotomy i j with hij | hij | hij
  · exact absurd h (OMA.P_oeis_a259542_R1_H2.lt_case (Set.mem_Ici.mp hi) hij)
  · exact hij
  · exact absurd h.symm (OMA.P_oeis_a259542_R1_H2.lt_case (Set.mem_Ici.mp hj) hij)
