import OMAReductions.R_oeis_a006960_R3

-- Reduction oeis-a006960.R3.H1.R1 of step oeis-a006960.R3.H1
-- Credit: @k-karthik-pai
namespace OMA.R_oeis_a006960_R3_H1_R1

open OMA.S_oeis_a006960
open OMA.R_oeis_a006960_R3 (ofDigits_column)

/- A width increase shifts reflection by one place. For adjacent
mirrored sums a,b the two new digits therefore receive carries
from columns of sums b,a respectively. Away from 9, each sum t
contributes t if small and t - 9 if large to the new pair total.
A 9 is safe beside a sum below 9, which cannot feed it a carry.
The remaining goals concern just the input word, with no output
digits or carry variables. -/

def H1 : Prop :=
  ∀ k : ℕ,
    let n := revAdd^[k] 196
    let L := (Nat.digits 10 n).length
    let s := fun i : ℕ => n / 10 ^ i % 10 + n / 10 ^ (L - 1 - i) % 10
    let w := fun t : ℕ => if t < 10 then t else t - 9
    10 ≤ s 0 →
    (∀ i < L, s i ≠ 9) →
    ∃ i : ℕ, i + 1 < L ∧ 10 ≤ w (s i) + w (s (i + 1))

def H2 : Prop :=
  ∀ k : ℕ,
    let n := revAdd^[k] 196
    let L := (Nat.digits 10 n).length
    let s := fun i : ℕ => n / 10 ^ i % 10 + n / 10 ^ (L - 1 - i) % 10
    let w := fun t : ℕ => if t < 10 then t else t - 9
    10 ≤ s 0 →
    (∃ i < L, s i = 9) →
    ∃ i : ℕ, i + 1 < L ∧ (s i = 9 → s (i + 1) < 9) ∧
      (s (i + 1) = 9 → s i < 9) ∧ 10 ≤ w (s i) + w (s (i + 1))

lemma incoming {a t u x : ℕ} (hu : u ≤ 1) (hx : x ≤ 1)
    (ha : t + 10 * u = a + x) (ht : t < 10) :
    (a < 9 → u = 0) ∧ (10 ≤ a → u = 1) := by omega

lemma contribution {a b u v y z : ℕ} (hu : u ≤ 1) (hv : v ≤ 1) (hz : z ≤ 1)
    (hin : (a < 9 → u = 0) ∧ (10 ≤ a → u = 1))
    (hprev : b < 9 → v = 0) (h9 : a = 9 → b < 9)
    (hy : y + 10 * z = a + v) :
    (if a < 10 then a else a - 9) + v ≤ y + u := by
  split <;> omega

-- The column identities follow palindrome_step_columns in the parent.
theorem main : H1 → H2 → OMA.R_oeis_a006960_R3.H1 := by
  intro h1 h2 k
  let n := revAdd^[k] 196
  let L := (Nat.digits 10 n).length
  let r := reverse n
  let m := n + r
  let s := fun i : ℕ => n / 10 ^ i % 10 + n / 10 ^ (L - 1 - i) % 10
  let y := fun i : ℕ => m / 10 ^ i % 10
  -- Truncating the sum includes the carry from the columns below i.
  let c := fun i : ℕ => m / 10 ^ i - (n / 10 ^ i + r / 10 ^ i)

  change 10 ^ L ≤ m →
    ∃ i < (Nat.digits 10 m).length, 10 ≤ y i + y ((Nat.digits 10 m).length - 1 - i)
  intro hm
  have hnlt : n < 10 ^ L := Nat.lt_base_pow_length_digits (by decide)
  have hrlt : r < 10 ^ L := by
    have hdigits (d : ℕ) (hd : d ∈ (Nat.digits 10 n).reverse) : d < 10 :=
      Nat.digits_lt_base (by decide) (List.mem_reverse.mp hd)
    simpa only [r, reverse, L, List.length_reverse] using
      Nat.ofDigits_lt_base_pow_length (by decide : 1 < 10) hdigits
  have hmlt : m < 10 ^ (L + 1) := by
    rw [Nat.pow_succ]
    dsimp [m]
    omega
  have hL : 0 < L := by
    by_contra! h
    have eq : L = 0 := by omega
    rw [eq, pow_zero] at hnlt hrlt hm
    dsimp [m] at hm
    omega
  have he : (Nat.digits 10 m).length = L + 1 := by
    have upper := (Nat.digits_length_le_iff (b := 10) (by decide) m).2 hmlt
    have lower : ¬ (Nat.digits 10 m).length ≤ L :=
      fun h => (Nat.not_lt.mpr hm) ((Nat.digits_length_le_iff (b := 10) (by decide) m).1 h)
    omega
  rw [he, Nat.add_sub_cancel]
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
  have hcL : c L = 1 := by
    have pos := (Nat.le_div_iff_mul_le (by positivity : 0 < 10 ^ L)).2
      (by simpa using hm : 1 * 10 ^ L ≤ m)
    have bound := hc L
    simp only [c, Nat.div_eq_of_lt hnlt, Nat.div_eq_of_lt hrlt] at bound ⊢
    omega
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
  have outer : 9 ≤ s 0 := by
    have a := hcol (L - 1) (by omega)
    have b := hc (L - 1)
    have ref := hs 0 hL
    simp only [Nat.sub_zero] at ref
    rw [show L - 1 + 1 = L by omega, ← ref] at a
    omega
  by_cases h9 : s 0 = 9
  · refine ⟨0, by omega, ?_⟩
    rw [Nat.sub_zero]
    have a := hcol 0 hL
    have b : 1 ≤ y L := by
      have d := hdigit m L
      rw [Nat.div_eq_of_lt hmlt] at d
      have e : 1 ≤ m / 10 ^ L := (Nat.le_div_iff_mul_le (by positivity)).2 (by simpa using hm)
      dsimp [y]
      omega
    omega
  have large : 10 ≤ s 0 := by omega
  let w := fun t : ℕ => if t < 10 then t else t - 9
  have pair : ∃ i : ℕ, i + 1 < L ∧ (s i = 9 → s (i + 1) < 9) ∧
      (s (i + 1) = 9 → s i < 9) ∧ 10 ≤ w (s i) + w (s (i + 1)) := by
    by_cases nine : ∃ i < L, s i = 9
    · exact h2 k large nine
    · have none : ∀ i < L, s i ≠ 9 := fun i hi e => nine ⟨i, hi, e⟩
      obtain ⟨i, hi, hw⟩ := h1 k large none
      exact ⟨i, hi, fun e => (none i (Nat.lt_of_succ_lt hi) e).elim,
        fun e => (none (i+1) hi e).elim, hw⟩
  obtain ⟨i, hi, ha, hb, hw⟩ := pair
  let j := L - 1 - (i + 1)
  have hj : j + 1 < L := by dsimp [j]; omega
  have eq : L - (i + 1) = j + 1 := by dsimp [j]; omega
  refine ⟨i+1, by omega, ?_⟩
  rw [eq]
  have a := incoming (hc (i+1)) (hc i) (hcol i (by omega)) (hylt i)
  have b := incoming (hc (j+1)) (hc j) (hcol j (by omega)) (hylt j)
  have ref : s (i+1) = s j := hs (i+1) hi
  rw [← ref] at b
  have d := hcol (j+1) hj
  rw [show j+1 = L - 1 - i by dsimp [j]; omega, ← hs i (by omega)] at d
  rw [show L - 1 - i = j+1 by dsimp [j]; omega] at d
  have u := contribution (hc (i+1)) (hc (j+1)) (hc _) a b.1 ha d
  have v := contribution (hc (j+1)) (hc (i+1)) (hc _) b a.1 hb (hcol (i+1) hi)
  dsimp only [w] at hw
  omega

end OMA.R_oeis_a006960_R3_H1_R1
