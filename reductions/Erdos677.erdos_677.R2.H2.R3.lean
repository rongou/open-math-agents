import OMAReductions.R_Erdos677_erdos_677_R2

-- Reduction Erdos677.erdos_677.R2.H2.R3 of step Erdos677.erdos_677.R2.H2
-- Credit: @AssamTx

namespace OMA.R_Erdos677_erdos_677_R2_H2_R3

/-- Reflect the interval about a multiple of every prime power of interest.
For each prime power dividing t, an entry x and the difference t-x
are divisible by it simultaneously. -/
def H1 : Prop := ∀ t n k : ℕ, n+k < t → t ∣ Finset.lcmInterval n k →
  t ∣ Finset.lcmInterval (t-n-k-1) k

/-- For a fixed separation d and length k, only test the finitely many
divisors t of the difference-window LCM as upper right endpoints. -/
def H2 : Prop := ∀ d k : ℕ, 5 ≤ k → k ≤ d →
  ∀ t ∈ (Finset.lcmInterval (d-1) k).divisors, d+k ≤ t →
    Finset.lcmInterval (t-k) k ≠ Finset.lcmInterval (t-k-d) k

theorem main : H1 → H2 → OMA.R_Erdos677_erdos_677_R2.H2 := by
  intro reflect finiteTest m n k hk hsep heq
  let d := m-n
  have hd : k ≤ d := by dsimp [d]; omega
  have hend : m+k ∈ Finset.Ioc m (m+k) := Finset.mem_Ioc.mpr ⟨by omega, le_rfl⟩
  have hup : m+k ∣ Finset.lcmInterval m k := Finset.dvd_lcm (f := id) hend
  have hdiv := reflect (m+k) n k (by omega) (heq ▸ hup)
  have hoff : m+k-n-k-1 = d-1 := by dsimp [d]; omega
  rw [hoff] at hdiv
  have hpos : Finset.lcmInterval (d-1) k ≠ 0 := by
    apply Finset.lcm_ne_zero_iff.mpr
    intro x hx
    have hx' := (Finset.mem_Ioc.mp hx).1
    change x ≠ 0
    omega
  have hh := finiteTest d k hk hd (m+k) (Nat.mem_divisors.mpr ⟨hdiv,hpos⟩)
    (by dsimp [d]; omega)
  have hn : m - d = n := by dsimp [d]; omega
  rw [Nat.add_sub_cancel, hn] at hh
  exact hh heq

end OMA.R_Erdos677_erdos_677_R2_H2_R3
