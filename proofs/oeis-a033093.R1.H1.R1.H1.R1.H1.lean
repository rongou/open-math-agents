import OMAReductions.R_oeis_a033093_R1_H1_R1_H1_R1

/-! For n=1+b²q and q positive, removing the units digit leaves bq.
Its units digit is zero. The divisor case uses the terminal-zero lemma
from @loopstudioapp's first reduction. Credit: @manolosake. -/

open OMA.S_oeis_a033093 OMA.R_oeis_a033093_R1_H1_R1_H1_R1

private theorem second_zero {n b : ℕ} (hn : 1 < n) (hb : 2 ≤ b)
    (hd : b ^ 2 ∣ n - 1) : 1 ≤ ((Nat.digits b n).filter (· = 0)).length := by
  obtain ⟨q, hq⟩ := hd
  have hpos : 0 < q := by
    by_contra! h
    have : q = 0 := by omega
    simp [this] at hq
    omega
  have he : n = 1 + b * (b * q) := by
    calc
      n = 1 + (n - 1) := by omega
      _ = _ := by rw [hq, pow_two, Nat.mul_assoc]
  have hdiv : n / b = b * q := by
    rw [he, Nat.add_mul_div_left _ _ (by omega : 0 < b), Nat.div_eq_of_lt (by omega : 1 < b), Nat.zero_add]
  have ht := OMA.R_oeis_a033093_R1.zero_digit hb (Nat.mul_pos (by omega) hpos) (dvd_mul_right b q)
  rw [Nat.digits_def' (by omega) (by omega : 0 < n), hdiv, List.filter_cons]
  split <;> simp_all

theorem OMA.solution : OMA.R_oeis_a033093_R1_H1_R1_H1_R1.H1 := by
  intro n hn
  let bases := (Finset.Icc 2 n).filter fun b => b ∣ n ∨ b ^ 2 ∣ n - 1
  change bases.card ≤ a n
  have included : bases ⊆ Finset.Icc 2 (n + 1) := by
    intro b hb
    obtain ⟨hb, _⟩ := Finset.mem_filter.mp hb
    exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hb).1, (Finset.mem_Icc.mp hb).2.trans (by omega)⟩
  calc
    bases.card = ∑ _b ∈ bases, (1 : ℕ) := by simp
    _ ≤ ∑ b ∈ bases, ((Nat.digits b n).filter (· = 0)).length := by
      apply Finset.sum_le_sum
      intro b hb
      obtain ⟨hr, h | h⟩ := Finset.mem_filter.mp hb
      · exact OMA.R_oeis_a033093_R1.zero_digit (Finset.mem_Icc.mp hr).1 (by omega) h
      · exact second_zero hn (Finset.mem_Icc.mp hr).1 h
    _ ≤ a n := Finset.sum_le_sum_of_subset (f := fun b => ((Nat.digits b n).filter (· = 0)).length) included
