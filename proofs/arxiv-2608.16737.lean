import OMAStatements.S_arxiv_2608_16737
import Mathlib

namespace OMA.P2608_16737

theorem esymm_cons (a : ℝ) (t : Multiset ℝ) (k : ℕ) :
    (a ::ₘ t).esymm (k + 1) = t.esymm (k + 1) + a * t.esymm k := by
  simp [Multiset.esymm, Multiset.powersetCard_cons, Multiset.map_map, Function.comp_def,
    Multiset.prod_cons, Multiset.sum_map_mul_left]

theorem esymm_zero' (t : Multiset ℝ) : t.esymm 0 = 1 := by
  simp [Multiset.esymm]

theorem main_ms (s : Multiset ℝ) : (∀ x ∈ s, 0 ≤ x) → ∀ k : ℕ,
    s.esymm k ≤ ((Multiset.card s).choose k : ℝ) * (s.sum / Multiset.card s) ^ k := by
  induction s using Multiset.induction_on with
  | empty =>
    intro _ k
    rcases k with _ | k
    · simp [esymm_zero']
    · rw [Multiset.esymm, Multiset.powersetCard_eq_empty _ (by simp)]
      simp
  | cons a t ih =>
    intro hs k
    have ha : 0 ≤ a := hs a (Multiset.mem_cons_self a t)
    have ht : ∀ x ∈ t, 0 ≤ x := fun x hx => hs x (Multiset.mem_cons_of_mem hx)
    rcases k with _ | k
    · simp [esymm_zero']
    rw [esymm_cons, Multiset.card_cons, Multiset.sum_cons]
    have hsum : 0 ≤ t.sum := Multiset.sum_nonneg ht
    have h1 := ih ht (k + 1)
    have h2 := ih ht k
    set n := Multiset.card t
    set m := t.sum / n with hmdef
    have hm : 0 ≤ m := div_nonneg hsum (Nat.cast_nonneg _)
    have htm : t.sum = n * m := by
      rcases Nat.eq_zero_or_pos n with h0 | hpos
      · have : t = 0 := Multiset.card_eq_zero.mp h0
        simp [this, h0]
      · rw [hmdef]; field_simp
    have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
    have hB := pow_add_mul_le_add_pow (a := m) (b := (a - m) / ((n : ℝ) + 1)) hm (by
      rw [show 2 * m + (a - m) / ((n : ℝ) + 1) = (2 * m * ((n : ℝ) + 1) + a - m) / ((n : ℝ) + 1) by
        field_simp; ring]
      apply div_nonneg _ (by positivity)
      nlinarith [Nat.cast_nonneg (α := ℝ) n]) (k + 1)
    have hμ : (a + t.sum) / ((n + 1 : ℕ) : ℝ) = m + (a - m) / ((n : ℝ) + 1) := by
      rw [htm]; push_cast; field_simp; ring
    have hc1 : (((n + 1).choose (k + 1) : ℕ) : ℝ) = (n.choose k : ℝ) + (n.choose (k + 1) : ℝ) := by
      exact_mod_cast Nat.choose_succ_succ n k
    have hc2 : (((n + 1).choose (k + 1) : ℕ) : ℝ) * ((k : ℝ) + 1) = ((n : ℝ) + 1) * n.choose k := by
      exact_mod_cast (Nat.add_one_mul_choose_eq n k).symm
    have e : (((n + 1).choose (k + 1) : ℕ) : ℝ) *
        (m ^ (k + 1) + ((k + 1 : ℕ) : ℝ) * m ^ (k + 1 - 1) * ((a - m) / ((n : ℝ) + 1))) =
        (n.choose (k + 1) : ℝ) * m ^ (k + 1) + a * ((n.choose k : ℝ) * m ^ k) := by
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
      rw [show (((n + 1).choose (k + 1) : ℕ) : ℝ) *
          (m ^ (k + 1) + ((k : ℝ) + 1) * m ^ k * ((a - m) / ((n : ℝ) + 1))) =
          (((n + 1).choose (k + 1) : ℕ) : ℝ) * m ^ (k + 1) +
            ((((n + 1).choose (k + 1) : ℕ) : ℝ) * ((k : ℝ) + 1)) * m ^ k * (a - m) / ((n : ℝ) + 1)
          by field_simp, hc2, hc1]
      field_simp
      ring
    rw [hμ]
    calc t.esymm (k + 1) + a * t.esymm k
        ≤ (n.choose (k + 1) : ℝ) * m ^ (k + 1) + a * ((n.choose k : ℝ) * m ^ k) :=
          add_le_add h1 (mul_le_mul_of_nonneg_left h2 ha)
      _ = (((n + 1).choose (k + 1) : ℕ) : ℝ) *
          (m ^ (k + 1) + ((k + 1 : ℕ) : ℝ) * m ^ (k + 1 - 1) * ((a - m) / ((n : ℝ) + 1))) := e.symm
      _ ≤ (((n + 1).choose (k + 1) : ℕ) : ℝ) * (m + (a - m) / ((n : ℝ) + 1)) ^ (k + 1) :=
          mul_le_mul_of_nonneg_left hB (Nat.cast_nonneg _)

end OMA.P2608_16737

open OMA.P2608_16737 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2608_16737.main := by
  intro h b hb k
  have := main_ms (Finset.univ.val.map b) (by
    intro x hx
    obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hx
    exact hb i) k
  rw [Finset.esymm_map_val] at this
  rw [Multiset.card_map, Finset.card_val, Finset.card_univ, Fintype.card_fin] at this
  exact this
