import OMAStatements.S_mo_214846
import Mathlib

open Finset in
theorem OMA.solution : type_of% @OMA.S_mo_214846.main := by
  intro n
  unfold OMA.S_mo_214846.G
  have hI : Finset.Icc 1 n = Finset.Ioc 0 n := by ext x; simp; omega
  have key : ∀ i ∈ Icc 1 n, ∀ j ∈ Icc 1 n,
      Nat.gcd i j = ∑ d ∈ Icc 1 n, (if d ∣ i then 1 else 0) * (if d ∣ j then 1 else 0) * Nat.totient d := by
    intro i hi j hj
    simp only [mem_Icc] at hi hj
    have hg : Nat.gcd i j ≠ 0 := by
      intro h; rw [Nat.gcd_eq_zero_iff] at h; omega
    conv_lhs => rw [← Nat.sum_totient (Nat.gcd i j)]
    have : ∀ d ∈ Icc 1 n, (if d ∣ i then 1 else 0) * (if d ∣ j then 1 else 0) * Nat.totient d
        = if d ∣ Nat.gcd i j then Nat.totient d else 0 := by
      intro d _
      by_cases h1 : d ∣ i <;> by_cases h2 : d ∣ j <;> simp [Nat.dvd_gcd_iff, h1, h2]
    rw [sum_congr rfl this, ← sum_filter]
    apply sum_congr _ (fun _ _ => rfl)
    ext d
    simp only [Nat.mem_divisors, mem_filter, mem_Icc]
    constructor
    · rintro ⟨hd, -⟩
      have := Nat.le_of_dvd (Nat.pos_of_ne_zero hg) hd
      have := Nat.gcd_le_left j (show 0 < i by omega)
      have := Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero hg)
      exact ⟨⟨by omega, by omega⟩, hd⟩
    · rintro ⟨-, hd⟩; exact ⟨hd, hg⟩
  rw [sum_congr rfl (fun i hi => sum_congr rfl (fun j hj => key i hi j hj))]
  have hc : ∀ d, ∑ i ∈ Icc 1 n, (if d ∣ i then 1 else 0) = n / d := by
    intro d
    rw [← sum_filter, sum_const, smul_eq_mul, mul_one, hI, Nat.Ioc_filter_dvd_card_eq_div]
  simp_rw [fun i => sum_comm (s := Icc 1 n) (t := Icc 1 n)
    (f := fun j d => (if d ∣ i then 1 else 0) * (if d ∣ j then 1 else 0) * Nat.totient d)]
  rw [sum_comm]
  apply sum_congr rfl
  intro d _
  simp_rw [mul_comm _ (Nat.totient d), ← mul_sum, ← sum_mul, hc]
  ring

