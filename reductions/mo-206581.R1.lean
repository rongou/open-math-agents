import OMAStatements.S_mo_206581

/-! Single versus pair harmonic mass along the greedy sequence.
A prime at offset 2k not selected by the rule forces a second prime
at a smaller positive offset. Summable overlaps cannot exhaust divergent
single mass. The surviving indices themselves have divergent mass. -/
namespace OMA.R_mo_206581_R1
open OMA.S_mo_206581 Filter

/-- Divergence for individual even translates of the extrapolated values. -/
def H1 : Prop := ∀ k : ℕ, 1 ≤ k →
  ¬ Summable (fun n : ℕ =>
    if (2 * p (n+1) - p n + 2*k).Prime then 1 / ((n : ℝ)+1) else 0)

/-- Convergence for pairs of distinct translates, the larger one even. -/
def H2 : Prop := ∀ k j : ℕ, 0 < j → j < 2*k →
  Summable (fun n : ℕ =>
    if (2 * p (n+1) - p n + 2*k).Prime ∧ (2 * p (n+1) - p n + j).Prime
    then 1 / ((n : ℝ)+1) else 0)


theorem greedy (n : ℕ) :
    (p (n+2)).Prime ∧ 2 * p (n+1) < p (n+2) + p n ∧
    ∀ q : ℕ, q.Prime → 2 * p (n+1) < q + p n → p (n+2) ≤ q := by
  let S := {q : ℕ | q.Prime ∧ 2 * p (n+1) < q + p n}
  have ne : S.Nonempty := by
    obtain ⟨q,h,hq⟩ := Nat.exists_infinite_primes (2 * p (n+1) + 1)
    exact ⟨q,hq,by omega⟩
  rw [p]
  have h := Nat.sInf_mem ne
  exact ⟨h.1,h.2,fun q hq ht => Nat.sInf_le (s := S) ⟨hq,ht⟩⟩

theorem rising (n : ℕ) : p n < p (n+1) := by
  induction n with
  | zero => simp [p]
  | succ n ih =>
    change p (n+1) < p (n+2)
    have := (greedy n).2.1
    omega

theorem mass (h₁ : H1) (h₂ : H2) (k : ℕ) (hk : 1 ≤ k) :
    ¬ Summable (fun n : ℕ => if s n = 2*k then 1 / ((n : ℝ)+1) else 0) := by
  intro hs
  let b := fun n => 2 * p (n+1) - p n
  let w := fun n : ℕ => 1 / ((n : ℝ)+1)
  let A := Finset.Ico 1 (2*k)
  let F := fun j n : ℕ => if (b n + 2*k).Prime ∧ (b n + j).Prime then w n else 0
  have hf : Summable (fun n => ∑ j ∈ A, F j n) := by
    apply summable_sum
    intro j hj
    exact h₂ k j (Finset.mem_Ico.mp hj).1 (Finset.mem_Ico.mp hj).2
  apply h₁ k hk
  refine (hs.add hf).of_nonneg_of_le (fun n => by split <;> positivity) ?_
  intro n
  change (if (b n + 2*k).Prime then w n else 0) ≤
    (if s n = 2*k then w n else 0) + ∑ j ∈ A, F j n
  have hw : 0 ≤ w n := by unfold w; positivity
  have nn : ∀ j ∈ A, 0 ≤ F j n := by intro j _; unfold F; split <;> simp [hw]
  have hn := Finset.sum_nonneg nn
  split
  next hp =>
    split
    · exact le_add_of_nonneg_right hn
    next miss =>
      obtain ⟨hq,hl,hmin⟩ := greedy n
      have hr := rising n
      have he : b n + p n = 2*p (n+1) := by unfold b; omega
      have hu := hmin _ hp (by omega)
      unfold s at miss
      let j := p (n+2) - b n
      have hj : j ∈ A := Finset.mem_Ico.mpr (by unfold j; omega)
      have eq : b n + j = p (n+2) := by unfold j; omega
      have hi := Finset.single_le_sum nn hj
      rw [zero_add]
      simpa only [F,eq,if_pos (And.intro hp hq)] using hi
  · split <;> simp [hn,add_nonneg hw hn]

theorem often (h₁ : H1) (h₂ : H2) (k : ℕ) (hk : 1 ≤ k) (N : ℕ) :
    ∃ n ≥ N, s n = 2*k := by
  by_contra! h
  apply mass h₁ h₂ k hk
  refine (summable_zero (β := ℕ) (α := ℝ)).congr_atTop ?_
  filter_upwards [eventually_ge_atTop N] with n hn
  simp [h n hn]

theorem main : H1 → H2 → type_of% @OMA.S_mo_206581.main := by
  intro h₁ h₂ k hk
  obtain ⟨n, _, hn⟩ := often h₁ h₂ k hk 0
  exact ⟨n, hn⟩

end OMA.R_mo_206581_R1
