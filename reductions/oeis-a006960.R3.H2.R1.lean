import OMAReductions.R_oeis_a006960_R3

-- Reduction oeis-a006960.R3.H2.R1 of step oeis-a006960.R3.H2
-- Credit: @k-karthik-pai
namespace OMA.R_oeis_a006960_R3_H2_R1

open OMA.S_oeis_a006960
open OMA.R_oeis_a006960_R3 (ofDigits_column)

/- At fixed width, mirrored sums in 5..8 or 15..18 force both
output digits to be at least five. An outer sum of nine also works.
In the residual alphabet, 4 and 14 need two incoming carries, while
9 needs two absent carries. Separate words with a 9 (which can
propagate a carry) from those with no carry propagation through 9. -/

def H1 : Prop :=
  ∀ k : ℕ,
    let n := revAdd^[k] 196
    let L := (Nat.digits 10 n).length
    let s := fun i : ℕ => n / 10 ^ i % 10 + n / 10 ^ (L - 1 - i) % 10
    let c := fun i : ℕ => revAdd n / 10 ^ i - (n / 10 ^ i + reverse n / 10 ^ i)
    revAdd n < 10 ^ L → (∃ j < L, 10 ≤ s j) →
    s 0 ≤ 4 → (∀ i < L, s i ≤ 4 ∨ 9 ≤ s i ∧ s i ≤ 14) →
    (∀ i < L, s i ≠ 9) →
    ∃ i < L, ((s i = 4 ∨ s i = 14) ∧ c i = 1 ∧ c (L - 1 - i) = 1)

def H2 : Prop :=
  ∀ k : ℕ,
    let n := revAdd^[k] 196
    let L := (Nat.digits 10 n).length
    let s := fun i : ℕ => n / 10 ^ i % 10 + n / 10 ^ (L - 1 - i) % 10
    let c := fun i : ℕ => revAdd n / 10 ^ i - (n / 10 ^ i + reverse n / 10 ^ i)
    revAdd n < 10 ^ L → (∃ j < L, 10 ≤ s j) →
    s 0 ≤ 4 → (∀ i < L, s i ≤ 4 ∨ 9 ≤ s i ∧ s i ≤ 14) →
    (∃ i < L, s i = 9) →
    ∃ i < L, ((s i = 4 ∨ s i = 14) ∧ c i = 1 ∧ c (L - 1 - i) = 1) ∨
      (s i = 9 ∧ c i = 0 ∧ c (L - 1 - i) = 0)

-- Column bookkeeping adapted from palindrome_step_columns in the parent.
theorem main : H1 → H2 → OMA.R_oeis_a006960_R3.H2 := by
  intro h1 h2 k
  let n := revAdd^[k] 196
  let L := (Nat.digits 10 n).length
  let r := reverse n
  let m := n + r
  let s := fun i : ℕ => n / 10 ^ i % 10 + n / 10 ^ (L - 1 - i) % 10
  let y := fun i : ℕ => m / 10 ^ i % 10
  -- Truncating the sum includes the carry from the columns below i.
  let c := fun i : ℕ => m / 10 ^ i - (n / 10 ^ i + r / 10 ^ i)

  change m < 10 ^ L → (∃ j < L, 10 ≤ s j) →
    ∃ i < (Nat.digits 10 m).length, 10 ≤ y i + y ((Nat.digits 10 m).length - 1 - i)
  intro hm hj
  have hL : 0 < L := by obtain ⟨j, hj, _⟩ := hj; omega
  have he : (Nat.digits 10 m).length = L :=
    le_antisymm ((Nat.digits_length_le_iff (b := 10) (by decide) m).2 hm)
      (Nat.le_length_digits_le 10 n m (by dsimp [m]; omega))
  rw [he]
  have hs (i : ℕ) (hi : i < L) : s i = s (L - 1 - i) := by
    have hindex : L - 1 - (L - 1 - i) = i := by omega
    dsimp only [s]
    rw [hindex, Nat.add_comm]
  have hrev (i : ℕ) (hi : i < L) : r / 10 ^ i % 10 = n / 10 ^ (L - 1 - i) % 10 := by
    dsimp [r, reverse]
    rw [ofDigits_column _ _ (fun d hd => Nat.digits_lt_base (by decide) (List.mem_reverse.mp hd)),
      List.getD_reverse i hi, Nat.getD_digits (b := 10) n _ (by decide)]
  have hc (i : ℕ) : c i ≤ 1 := by
    dsimp [c, m]
    rw [Nat.add_div (Nat.pow_pos_iff.mpr (Or.inl (by decide : 0 < 10)))]
    split <;> omega
  have hc₀ : (c 0) = 0 := by simp [c, m]
  have hcL : c L = 0 := by simp [c, Nat.div_eq_of_lt hm]
  have hquot (i : ℕ) : m / 10 ^ i = n / 10 ^ i + r / 10 ^ i + c i := by
    have hle := Nat.div_add_div_le_add_div (x := n) (y := r) (z := 10 ^ i)
    change n / 10 ^ i + r / 10 ^ i ≤ m / 10 ^ i at hle
    dsimp only [c]
    omega
  have hdigit (a i : ℕ) : a / 10 ^ i % 10 + 10 * (a / 10 ^ (i + 1)) = a / 10 ^ i := by
    rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul]
    exact Nat.mod_add_div _ _
  have hcol (i : ℕ) (hi : i < L) : y i + 10 * c (i + 1) = s i + c i := by
    have ha := hdigit n i
    have hb := hdigit r i
    have hm := hdigit m i
    have hq := hquot i
    have hq' := hquot (i + 1)
    rw [hrev i hi] at hb
    dsimp only [y, s]
    omega
  have hylt (i : ℕ) : y i < 10 := Nat.mod_lt _ (by decide)
  by_contra bad
  have small (i : ℕ) (hi : i < L) : y i + y (L - 1 - i) < 10 :=
    Nat.lt_of_not_ge (fun h => bad ⟨i, hi, h⟩)
  have outer : s 0 ≤ 4 := by
    have a := hcol 0 hL
    have b := hcol (L - 1) (by omega)
    have ref := hs 0 hL
    simp only [Nat.sub_zero] at ref
    rw [show L - 1 + 1 = L by omega, ← ref] at b
    have d := small 0 hL
    simp only [Nat.sub_zero] at d
    omega
  have bands (i : ℕ) (hi : i < L) : s i ≤ 4 ∨ 9 ≤ s i ∧ s i ≤ 14 := by
    have a := hcol i hi
    have b := hcol (L - 1 - i) (by omega)
    rw [← hs i hi] at b
    have d := small i hi
    have e := hc (i + 1)
    have f := hc (L - 1 - i + 1)
    have g := hc i
    have h := hc (L - 1 - i)
    omega
  have witness : ∃ i < L, ((s i = 4 ∨ s i = 14) ∧ c i = 1 ∧ c (L - 1 - i) = 1) ∨
      (s i = 9 ∧ c i = 0 ∧ c (L - 1 - i) = 0) := by
    by_cases nine : ∃ i < L, s i = 9
    · exact h2 k hm hj outer bands nine
    · obtain ⟨i, hi, h⟩ := h1 k hm hj outer bands
        (fun i hi eq => nine ⟨i, hi, eq⟩)
      exact ⟨i, hi, Or.inl h⟩
  obtain ⟨i, hi, hw⟩ := witness
  have a := hcol i hi
  have b := hcol (L - 1 - i) (by omega)
  rw [← hs i hi] at b
  have d := small i hi
  have e := hc (i + 1)
  have f := hc (L - 1 - i + 1)
  omega

end OMA.R_oeis_a006960_R3_H2_R1
