import OMAReductions.R_Erdos897_erdos_897_variants_parts_ii_R1_H1_R1

-- Step Erdos897.erdos_897.variants.parts.ii.R1.H1.R1.H1: hypothesis H1 of reduction Erdos897.erdos_897.variants.parts.ii.R1.H1.R1
-- Credit: @absane

/-!
Take `n = 2 ^ (2 ^ j)`, so `n + 1` is the Fermat number `F j` and `f n = 2 ^ j * f 2`.
Fermat numbers are pairwise coprime, so each prime `q ≤ B` divides at most one of them; hence for
all large `j` every prime factor of `F j` exceeds `B`. Choosing `B` for the slope
`A = (|C| + 1) * f 2 / log 2`, complete additivity gives `f (F j) ≥ A * log (F j) > A * 2 ^ j * log 2
= (|C| + 1) * f n`, so `f (n + 1) / f n > C`.
-/

namespace OMA.Erdos897H1

/-- For a completely additive `f`, if every prime factor `p` of `m ≥ 1` has `A * log p ≤ f p`,
then `A * log m ≤ f m`. -/
theorem log_le_of_factors (f : ℕ → ℝ) (hf : ∀ a b : ℕ, 0 < a → 0 < b → f (a * b) = f a + f b)
    (A : ℝ) : ∀ m : ℕ, 0 < m → (∀ p : ℕ, p.Prime → p ∣ m → A * Real.log p ≤ f p) →
      A * Real.log m ≤ f m := by
  have f1 : f 1 = 0 := by have := hf 1 1 one_pos one_pos; simp at this; linarith
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm hp
    rcases Nat.lt_or_ge 1 m with h1 | h1
    · have hpm := Nat.minFac_prime (show m ≠ 1 by omega)
      obtain ⟨k, hk⟩ := Nat.minFac_dvd m
      have hk0 : 0 < k := by rcases Nat.eq_zero_or_pos k with h | h <;> [simp [h] at hk; exact h] <;> omega
      have hklt : k < m := by
        rw [hk]; exact lt_mul_left hk0 hpm.one_lt
      have ihk := ih k hklt hk0 (fun p pp hd => hp p pp (hk ▸ dvd_mul_of_dvd_right hd _))
      have hp1 := hp _ hpm (Nat.minFac_dvd m)
      rw [hk, hf _ _ hpm.pos hk0, Nat.cast_mul,
        Real.log_mul (by exact_mod_cast hpm.pos.ne') (by exact_mod_cast hk0.ne')]
      linarith
    · have : m = 1 := by omega
      subst this; simp [f1]

theorem f_two_pow (f : ℕ → ℝ) (hf : ∀ a b : ℕ, 0 < a → 0 < b → f (a * b) = f a + f b) :
    ∀ k : ℕ, f (2 ^ k) = k * f 2 := by
  have f1 : f 1 = 0 := by have := hf 1 1 one_pos one_pos; simp at this; linarith
  intro k
  induction k with
  | zero => simp [f1]
  | succ k ih =>
    rw [pow_succ, hf _ _ (by positivity) two_pos, ih]; push_cast; ring

end OMA.Erdos897H1

open OMA.Erdos897H1 in
theorem OMA.solution : OMA.R_Erdos897_erdos_897_variants_parts_ii_R1_H1_R1.H1 := by
  intro f hf hpos hgrow C N
  have hf2 : 0 < f 2 := hpos 2 Nat.prime_two
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set A : ℝ := (|C| + 1) * f 2 / Real.log 2 with hA
  have hA0 : 0 < A := by positivity
  obtain ⟨B, hB⟩ := hgrow A
  -- only finitely many Fermat numbers have a prime factor `≤ B`
  have hfin : {j : ℕ | ∃ q : ℕ, q.Prime ∧ q ≤ B ∧ q ∣ Nat.fermatNumber j}.Finite := by
    have hsub : {j : ℕ | ∃ q : ℕ, q.Prime ∧ q ≤ B ∧ q ∣ Nat.fermatNumber j} ⊆
        ⋃ q ∈ Finset.range (B + 1), {j : ℕ | q.Prime ∧ q ∣ Nat.fermatNumber j} := by
      rintro j ⟨q, hq, hqB, hd⟩
      simp only [Set.mem_iUnion, Finset.mem_range, Set.mem_setOf_eq]
      exact ⟨q, by omega, hq, hd⟩
    refine Set.Finite.subset (Set.Finite.biUnion (Finset.finite_toSet _) fun q _ => ?_) hsub
    refine Set.Subsingleton.finite fun j hj k hk => ?_
    by_contra hjk
    have hc := Nat.coprime_fermatNumber_fermatNumber hjk
    exact hj.1.one_lt.ne' (Nat.dvd_one.mp (hc ▸ Nat.dvd_gcd hj.2 hk.2))
  obtain ⟨M, hM⟩ := hfin.bddAbove
  set j := max N (M + 1)
  have hjbad : j ∉ {j : ℕ | ∃ q : ℕ, q.Prime ∧ q ≤ B ∧ q ∣ Nat.fermatNumber j} := fun h => by
    have := hM h; omega
  simp only [Set.mem_setOf_eq, not_exists, not_and] at hjbad
  refine ⟨2 ^ (2 ^ j), ?_, ?_⟩
  · calc N ≤ j := le_max_left _ _
      _ ≤ 2 ^ j := (Nat.lt_two_pow_self).le
      _ ≤ 2 ^ (2 ^ j) := (Nat.lt_two_pow_self).le
  have hF : 0 < Nat.fermatNumber j := Nat.succ_pos _
  have hlow : A * Real.log (Nat.fermatNumber j) ≤ f (Nat.fermatNumber j) :=
    log_le_of_factors f hf A _ hF fun p hp hd => by
      by_cases hpB : B < p
      · exact (hB p hp hpB).le
      · exact absurd hd (hjbad p hp (by omega))
  have hfn : f (2 ^ (2 ^ j)) = (2 ^ j : ℕ) * f 2 := by rw [f_two_pow f hf]
  have hfn0 : 0 < f (2 ^ (2 ^ j)) := by rw [hfn]; positivity
  have hlog : ((2 ^ j : ℕ) : ℝ) * Real.log 2 < Real.log (Nat.fermatNumber j) := by
    rw [← Real.log_pow]
    apply Real.log_lt_log (by positivity)
    unfold Nat.fermatNumber; push_cast; linarith
  rw [lt_div_iff₀ hfn0, hfn]
  have key : A * (((2 ^ j : ℕ) : ℝ) * Real.log 2) = (|C| + 1) * (((2 ^ j : ℕ) : ℝ) * f 2) := by
    rw [hA]; field_simp
  have hpowpos : (0 : ℝ) < ((2 ^ j : ℕ) : ℝ) := by positivity
  have hCabs : C * (((2 ^ j : ℕ) : ℝ) * f 2) < (|C| + 1) * (((2 ^ j : ℕ) : ℝ) * f 2) := by
    have : C < |C| + 1 := by linarith [le_abs_self C]
    exact mul_lt_mul_of_pos_right this (by positivity)
  have : 2 ^ (2 ^ j) + 1 = Nat.fermatNumber j := rfl
  rw [this]
  nlinarith [mul_lt_mul_of_pos_left hlog hA0]
