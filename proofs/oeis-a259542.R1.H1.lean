import OMAReductions.R_oeis_a259542_R1

-- Step oeis-a259542.R1.H1: hypothesis H1 of reduction oeis-a259542.R1
-- Credit: @YevhenDiachenko0
-- H1 := Set.MapsTo a (Set.Ici 1) {m : ℕ | Odd m}

/-!
Every term is odd. The candidate set of the greedy rule is never empty, so each new term `m`
satisfies `last + m = k * (k + 1)`, which is even; starting from the odd term `1`, every term is odd.
-/

namespace OMA.P_oeis_a259542_R1_H1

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

/-- The last entry of every prefix is odd. -/
theorem last_odd : ∀ n, Odd ((pre n).getLastD 0)
  | 0 => by simp [pre]
  | n + 1 => by
    rw [last_succ]
    obtain ⟨-, -, k, hk⟩ := cand_spec (pre n)
    have he : (k * (k + 1)) % 2 = 0 := Nat.even_iff.mp (Nat.even_mul_succ_self k)
    have ho : (pre n).getLastD 0 % 2 = 1 := Nat.odd_iff.mp (last_odd n)
    rw [Nat.odd_iff]
    omega

end OMA.P_oeis_a259542_R1_H1

theorem OMA.solution : OMA.R_oeis_a259542_R1.H1 := by
  intro n _
  exact OMA.P_oeis_a259542_R1_H1.last_odd (n - 1)
