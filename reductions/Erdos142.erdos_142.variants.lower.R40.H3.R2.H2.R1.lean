import OMAReductions.R_Erdos142_erdos_142_variants_lower_R40_H3_R2

namespace OMA.R_Erdos142_erdos_142_variants_lower_R40_H3_R2_H2_R1

open Filter

/-- The inverse cubic logarithmic consequence of the quasipolynomial
bound for five-term-progression-free subsets of an interval. -/
def H1 : Prop :=
  ∀ᶠ j : ℕ in atTop, ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 (4 ^ j) →
    (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < 5, a + i * d ∈ S) →
    j ^ 3 * S.card ≤ 4 ^ j

/-- The largest colour class in a finite interval has at least average size. -/
def H2 : Prop :=
  ∀ N r : ℕ, 0 < r → ∀ f : ℕ → Fin r, ∃ c : Fin r,
    N ≤ r * ((Finset.Icc 1 N).filter fun x => f x = c).card

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R40_H3_R2.H2 := by
  intro hfree hfiber K hK
  filter_upwards [hfree, eventually_ge_atTop (K + 1)] with j hj hlarge
  intro f
  have hjpos : 0 < j := by omega
  obtain ⟨c, hc⟩ := hfiber (4 ^ j) (K * j ^ 2) (by positivity) f
  let S := (Finset.Icc 1 (4 ^ j)).filter fun x => f x = c
  change 4 ^ j ≤ K * j ^ 2 * S.card at hc
  have hspos : 0 < S.card := by
    by_contra! hz
    simp [Nat.eq_zero_of_le_zero hz] at hc
  have hcoef : K * j ^ 2 < j ^ 3 := by
    rw [pow_succ j 2, mul_comm (j ^ 2)]
    exact Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
  have hprog : ∃ a d : ℕ, 0 < d ∧ ∀ i < 5, a + i * d ∈ S := by
    by_contra hn
    exact (not_lt_of_ge (hj S (Finset.filter_subset _ _) hn))
      (hc.trans_lt (Nat.mul_lt_mul_of_pos_right hcoef hspos))
  obtain ⟨a, d, hd, hap⟩ := hprog
  have ha : a ∈ S := by simpa using hap 0 (by decide)
  refine ⟨a, d, hd, fun i hi => ?_⟩
  obtain ⟨hx, he⟩ := Finset.mem_filter.mp (hap i hi)
  exact ⟨hx, he.trans (Finset.mem_filter.mp ha).2.symm⟩

end OMA.R_Erdos142_erdos_142_variants_lower_R40_H3_R2_H2_R1
