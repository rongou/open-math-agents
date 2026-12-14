import OMAReductions.R_oeis_a006093_R2_H2_R1_H1_R1
import Mathlib

/-!
Reduction `oeis-a006093.R2.H2.R1.H1.R1.H2.R1` of step `H2` of `oeis-a006093.R2.H2.R1.H1.R1`:
certifying a strict crossing at consecutive shifts `a, a + 1` given `intervalSum 1 m s t < intervalSum 1 m i j`
and `intervalSum b m i j < intervalSum b m s t`.

1. Eliminates all intervals with `t - s ≤ j - i` (since then `intervalSum d m s t < intervalSum d m i j`
   for every positive shift `d ≥ 1`, contradicting the sign reversal at `b > 1`).
2. Performs the discrete maximization step (`a = max' {k ∈ [1, b) | intervalSum k m s t < intervalSum k m i j}`),
   eliminating the existential quantifier `∃ a` and reducing `H2` to non-collision at the exact
   crossing integer `d = a + 1 ≥ 2` where `intervalSum (d - 1) m s t < intervalSum (d - 1) m i j`.
3. Splits the remaining non-collision obstruction by exponent regime into `m = 1`, `m = 2`, and `3 ≤ m`.
-/

namespace OMA.R_oeis_a006093_R2_H2_R1_H1_R1_H2_R1

open scoped BigOperators
open Finset OMA.S_oeis_a006093

/-- Linear-exponent crossing obstruction (`m = 1`, `d ≥ 2`): no collision immediately after `intervalSum (d-1) >`. -/
def H1 : Prop :=
  ∀ (d : ℤ) (i j s t : ℕ), 2 ≤ d → 0 < i → i ≤ j → j < s → j - i < t - s →
    intervalSum (d - 1) 1 s t < intervalSum (d - 1) 1 i j →
    intervalSum d 1 i j ≠ intervalSum d 1 s t

/-- Quadratic-exponent crossing obstruction (`m = 2`, `d ≥ 2`): no collision immediately after `intervalSum (d-1) >`. -/
def H2 : Prop :=
  ∀ (d : ℤ) (i j s t : ℕ), 2 ≤ d → 0 < i → i ≤ j → j < s → j - i < t - s →
    intervalSum (d - 1) 2 s t < intervalSum (d - 1) 2 i j →
    intervalSum d 2 i j ≠ intervalSum d 2 s t

/-- Higher-exponent crossing obstruction (`3 ≤ m`, `d ≥ 2`): no collision immediately after `intervalSum (d-1) >`. -/
def H3 : Prop :=
  ∀ (d : ℤ) (m i j s t : ℕ), 2 ≤ d → 3 ≤ m → 0 < i → i ≤ j → j < s → j - i < t - s →
    intervalSum (d - 1) m s t < intervalSum (d - 1) m i j →
    intervalSum d m i j ≠ intervalSum d m s t

section Helpers

private lemma len_elim_shift {d : ℤ} {m i j s t : ℕ} (hd : 0 < d) (hm : 0 < m)
    (hi : 0 < i) (hij : i ≤ j) (hjs : j < s) (hst : s ≤ t) (hlen : t - s ≤ j - i) :
    intervalSum d m s t < intervalSum d m i j := by
  let term (k : ℕ) : ℚ := 1 / ((Nat.nth Nat.Prime (k - 1) : ℚ) + (d : ℚ)) ^ m
  have hterm_pos : ∀ k, 0 < term k := fun k => by
    dsimp [term]
    have hdQ : (0 : ℚ) < d := by exact_mod_cast hd
    positivity
  have hsum_st : intervalSum d m s t = ∑ r ∈ Finset.range (t - s + 1), term (s + r) := by
    unfold intervalSum
    symm
    refine Finset.sum_bij (fun r _ => s + r) ?_ ?_ ?_ ?_
    · intro r hr
      rw [Finset.mem_range] at hr
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro r₁ _ r₂ _ h
      omega
    · intro k hk
      rw [Finset.mem_Icc] at hk
      exact ⟨k - s, Finset.mem_range.mpr (by omega), by omega⟩
    · intro r _
      dsimp [term]
  have hsum_part : (∑ r ∈ Finset.range (t - s + 1), term (i + r)) ≤ intervalSum d m i j := by
    unfold intervalSum
    have hinj : ∀ r₁ ∈ Finset.range (t - s + 1), ∀ r₂ ∈ Finset.range (t - s + 1),
        i + r₁ = i + r₂ → r₁ = r₂ := fun _ _ _ _ h => by omega
    rw [← Finset.sum_image (f := term) hinj]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun k _ _ => (hterm_pos k).le)
    · intro k hk
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hk
      rw [Finset.mem_range] at hr
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hlt : (∑ r ∈ Finset.range (t - s + 1), term (s + r)) <
      ∑ r ∈ Finset.range (t - s + 1), term (i + r) := by
    refine Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩ ?_
    intro r _
    dsimp [term]
    have hdQ : (0 : ℚ) < d := by exact_mod_cast hd
    apply one_div_lt_one_div_of_lt
    · positivity
    · apply pow_lt_pow_left₀ _ (by positivity) hm.ne'
      have hplt : Nat.nth Nat.Prime (i + r - 1) < Nat.nth Nat.Prime (s + r - 1) :=
        Nat.nth_strictMono Nat.infinite_setOfPred_prime (by omega)
      have hpltQ : (Nat.nth Nat.Prime (i + r - 1) : ℚ) < Nat.nth Nat.Prime (s + r - 1) := by
        exact_mod_cast hplt
      linarith
  linarith [hsum_st, hsum_part, hlt]

end Helpers

theorem main : H1 → H2 → H3 → OMA.R_oeis_a006093_R2_H2_R1_H1_R1.H2 := by
  intro h1 h2 h3 m i j s t b hm hi hij hjs hst hb hleft hright
  classical
  have hlen' : j - i < t - s := by
    by_contra hle
    have hlen : t - s ≤ j - i := Nat.le_of_not_lt hle
    have hbad := len_elim_shift (by omega : 0 < b) hm hi hij hjs hst hlen
    linarith
  let S : Finset ℕ := (Finset.Ico 1 b.toNat).filter
    (fun k => intervalSum (k : ℤ) m s t < intervalSum (k : ℤ) m i j)
  have hb_eq : (b.toNat : ℤ) = b := Int.toNat_of_nonneg (by omega)
  have h1mem : 1 ∈ S := by
    rw [Finset.mem_filter, Finset.mem_Ico]
    exact ⟨⟨le_rfl, by omega⟩, by simpa using hleft⟩
  let aN : ℕ := S.max' ⟨1, h1mem⟩
  have ha_mem : aN ∈ S := Finset.max'_mem S ⟨1, h1mem⟩
  have ha_prop := Finset.mem_filter.mp ha_mem
  have ha_ico := Finset.mem_Ico.mp ha_prop.1
  have ha1 : 1 ≤ aN := ha_ico.1
  have hab : aN < b.toNat := ha_ico.2
  refine ⟨(aN : ℤ), by exact_mod_cast ha1, by omega, ha_prop.2, ?_⟩
  by_cases htop : aN + 1 = b.toNat
  · have htopZ : (aN : ℤ) + 1 = b := by omega
    rw [htopZ]
    exact hright
  · have hnot : aN + 1 ∉ S := by
      intro hmem
      have hle := Finset.le_max' S (aN + 1) hmem
      change aN + 1 ≤ aN at hle
      omega
    have hnot_lt : ¬ intervalSum ((aN : ℤ) + 1) m s t < intervalSum ((aN : ℤ) + 1) m i j := by
      intro hlt
      apply hnot
      rw [Finset.mem_filter, Finset.mem_Ico]
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      simpa [Nat.cast_add, Nat.cast_one] using hlt
    have hle : intervalSum ((aN : ℤ) + 1) m i j ≤ intervalSum ((aN : ℤ) + 1) m s t :=
      le_of_not_gt hnot_lt
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact hlt
    · exfalso
      have hd2 : 2 ≤ (aN : ℤ) + 1 := by omega
      have hprev : intervalSum (((aN : ℤ) + 1) - 1) m s t < intervalSum (((aN : ℤ) + 1) - 1) m i j := by
        simpa using ha_prop.2
      rcases eq_or_lt_of_le (show 1 ≤ m from hm) with rfl | hm2
      · exact h1 ((aN : ℤ) + 1) i j s t hd2 hi hij hjs hlen' hprev heq
      · rcases eq_or_lt_of_le (show 2 ≤ m from hm2) with rfl | hm3
        · exact h2 ((aN : ℤ) + 1) i j s t hd2 hi hij hjs hlen' hprev heq
        · exact h3 ((aN : ℤ) + 1) m i j s t hd2 hm3 hi hij hjs hlen' hprev heq

end OMA.R_oeis_a006093_R2_H2_R1_H1_R1_H2_R1
