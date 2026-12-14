import OMAReductions.R_oeis_a248142_R1

/- Apéry reflection (Malik and Straub, Lemma 6.2). The unsquared summand satisfies a recurrence
whose coefficient (n-k)(n+k+1) is invariant under n ↦ -1-n. -/

namespace AperyReflection

open OMA.S_oeis_a248142

def term (p n k : ℕ) : ZMod p := (n.choose k : ZMod p) * ((n + k).choose k : ZMod p)

lemma step (p n k : ℕ) :
    term p n (k+1) * ((k : ZMod p) + 1)^2 =
    term p n k * ((n : ZMod p) - k) * (n + (k : ZMod p) + 1) := by
  by_cases h : k ≤ n
  · have u := congrArg (fun a : ℕ => (a : ZMod p)) (Nat.choose_succ_right_eq n k)
    have v := congrArg (fun a : ℕ => (a : ZMod p)) (Nat.add_one_mul_choose_eq (n+k) k)
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub h, Nat.cast_add, Nat.cast_one] at u
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one] at v
    unfold term
    rw [← Nat.add_assoc n k 1]
    calc
      _ = ((n.choose (k+1) : ZMod p) * (k + (1 : ZMod p))) *
          (((n+k+1).choose (k+1) : ZMod p) * (k + (1 : ZMod p))) := by ring
      _ = _ := by rw [u, ← v]; ring
  · simp [term, Nat.choose_eq_zero_of_lt (show n < k by omega),
      Nat.choose_eq_zero_of_lt (show n < k+1 by omega)]

lemma reflect (p : ℕ) (hp : p.Prime) (j : ℕ) (hj : j ≤ p - 1) (k : ℕ) (hk : k < p) :
    term p (p - 1 - j) k = term p j k := by
  let _ : Fact p.Prime := ⟨hp⟩
  induction k with
  | zero => simp [term]
  | succ k ih =>
    have hn : (k : ZMod p) + 1 ≠ 0 := by
      rw [← Nat.cast_one (R := ZMod p), ← Nat.cast_add, ne_eq, ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_of_pos_of_lt (by omega) hk
    have hcast : ((p - 1 - j : ℕ) : ZMod p) = -1 - (j : ZMod p) := by
      rw [Nat.cast_sub hj, Nat.cast_sub hp.one_le, ZMod.natCast_self, Nat.cast_one, zero_sub]
    apply mul_right_cancel₀ (pow_ne_zero 2 hn)
    rw [step, step, ih (by omega), hcast]
    ring

lemma expand (p n : ℕ) (hn : n < p) :
    (A n : ZMod p) = ∑ k ∈ Finset.range p, term p n k ^ 2 := by
  unfold A
  rw [Nat.cast_sum]
  refine Eq.trans ?_ (Finset.sum_subset (Finset.range_mono (show n + 1 ≤ p by omega)) ?_)
  · apply Finset.sum_congr rfl
    intro k _
    simp [term, mul_pow]
  · intro k _ hk
    simp only [Finset.mem_range] at hk
    simp [term, Nat.choose_eq_zero_of_lt (show n < k by omega)]

end AperyReflection

open AperyReflection

theorem OMA.solution : OMA.R_oeis_a248142_R1.H2 := by
  intro p hp j hj
  have := hp.pos
  rw [expand p _ (by omega), expand p j (by omega)]
  exact Finset.sum_congr rfl fun k hk =>
    congrArg (fun x : ZMod p => x ^ 2) (reflect p hp j hj k (Finset.mem_range.mp hk))
