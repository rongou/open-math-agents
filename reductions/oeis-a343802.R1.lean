import OMAStatements.S_oeis_a343802

/-!
# A343802 from two signed Möbius sums

Chai Wah Wu's OEIS conjecture uses the least index at which the totient sum
reaches a power of ten. The two steps bound explicit sums on either side of
the proposed index. Their weights are triangular numbers of integer quotients.
The transform also holds at zero, the lower endpoint for the first term.
Source: https://oeis.org/A343802. Original Lean statement by @jarrettbranch.
-/

open Finset ArithmeticFunction OMA.S_oeis_a343802

namespace OMA.R_oeis_a343802_R1

/-- The sum just before the first proposed index stays below the threshold. -/
def H1 : Prop := ∀ n : ℕ,
  let N := (F n).toNat - 1
  (∑ d ∈ Ioc 0 N, moebius d * (((N / d + 1) * (N / d) / 2 : ℕ) : ℤ)) < 10 ^ n

/-- The sum at the second proposed index reaches the threshold. -/
def H2 : Prop := ∀ n : ℕ,
  let N := (F n).toNat + 1
  (10 : ℤ) ^ n ≤ ∑ d ∈ Ioc 0 N, moebius d * (((N / d + 1) * (N / d) / 2 : ℕ) : ℤ)

lemma totient_convolution (n : ℕ) (hn : 0 < n) :
    (moebius * (ArithmeticFunction.id : ArithmeticFunction ℤ)) n = (n.totient : ℤ) := by
  have inversion := (sum_eq_iff_sum_smul_moebius_eq (f := fun k => (k.totient : ℤ))
    (g := fun k => (k : ℤ))).mp (fun k _ => by exact_mod_cast Nat.sum_totient k) n hn
  simpa only [ArithmeticFunction.mul_apply, natCoe_apply, ArithmeticFunction.id_apply,
    zsmul_eq_mul, Int.cast_id] using inversion

lemma triangular_sum (k : ℕ) : (∑ m ∈ Ioc 0 k, (m : ℤ)) = ↑((k + 1) * k / 2) := by
  have withZero : Icc 0 k = insert 0 (Ioc 0 k) := by ext i; simp
  have h := sum_range_id (k + 1)
  rw [Nat.range_succ_eq_Icc_zero, withZero, sum_insert (by simp), zero_add] at h
  rw [← Nat.cast_sum, show (∑ m ∈ Ioc 0 k, m) = (k + 1) * k / 2 by simpa using h]

lemma summatory_totient (N : ℕ) :
    ↑(∑ n ∈ Icc 1 N, n.totient) = ∑ d ∈ Ioc 0 N, moebius d *
      (((N / d + 1) * (N / d) / 2 : ℕ) : ℤ) := by
  rw [show Icc 1 N = Ioc 0 N from Icc_succ_left_eq_Ioc _ _, Nat.cast_sum]
  calc ∑ n ∈ Ioc 0 N, (n.totient : ℤ)
      = ∑ n ∈ Ioc 0 N, (moebius * (ArithmeticFunction.id : ArithmeticFunction ℤ)) n :=
        sum_congr rfl fun n hn => (totient_convolution n (mem_Ioc.mp hn).1).symm
    _ = _ := by
      rw [sum_Ioc_mul_eq_sum_sum]
      simp only [natCoe_apply, ArithmeticFunction.id_apply, triangular_sum]

lemma floor_nonneg (n : ℕ) : 0 ≤ F n := by
  unfold F
  split <;> apply Int.floor_nonneg.mpr <;> positivity

lemma threshold_iff (n : ℕ) :
    ((a n : ℤ) = F n ∨ (a n : ℤ) = F n + 1) ↔
      (∑ i ∈ Icc 1 ((F n).toNat - 1), Nat.totient i) < 10 ^ n ∧
      10 ^ n ≤ ∑ i ∈ Icc 1 ((F n).toNat + 1), Nat.totient i := by
  let S (k : ℕ) := ∑ i ∈ Icc 1 k, Nat.totient i
  have mono : Monotone S := fun _ _ h => sum_le_sum_of_subset (Icc_subset_Icc_right h)
  have hlarge (k : ℕ) : k ≤ S k := by
    calc k = ∑ _i ∈ Icc 1 k, 1 := by simp
      _ ≤ S k := sum_le_sum fun i hi => Nat.totient_pos.mpr (mem_Icc.mp hi).1
  have ne : ({k : ℕ | 0 < k ∧ 10 ^ n ≤ S k} : Set ℕ).Nonempty :=
    ⟨10 ^ n, by positivity, hlarge _⟩
  have ha : 0 < a n ∧ 10 ^ n ≤ S (a n) := Nat.sInf_mem ne
  have least (k : ℕ) (h : 0 < k ∧ 10 ^ n ≤ S k) : a n ≤ k := Nat.sInf_le h
  have hf := Int.toNat_of_nonneg (floor_nonneg n)
  change _ ↔ S ((F n).toNat - 1) < 10 ^ n ∧ 10 ^ n ≤ S ((F n).toNat + 1)
  constructor
  · intro h
    constructor
    · by_contra! bad
      have pos : 0 < (F n).toNat - 1 := by
        by_contra! hn
        have hz : (F n).toNat - 1 = 0 := by omega
        simp [hz, S] at bad
      have := least _ ⟨pos, bad⟩
      omega
    · exact ha.2.trans (mono (by omega))
  · rintro ⟨lo, hi⟩
    have upper := least _ ⟨by omega, hi⟩
    have lower : (F n).toNat ≤ a n := by
      by_contra! bad
      exact lo.not_ge (ha.2.trans (mono (by omega)))
    omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a343802.main := by
  intro lower upper n
  apply (threshold_iff n).2
  have lo := lower n
  have hi := upper n
  dsimp only at lo hi
  rw [← summatory_totient] at lo hi
  exact ⟨by exact_mod_cast lo, by exact_mod_cast hi⟩

end OMA.R_oeis_a343802_R1
