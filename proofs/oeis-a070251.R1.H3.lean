import OMAReductions.R_oeis_a070251_R1
import Mathlib

open OMA.S_oeis_a070251

namespace OMA.P_a070251

/-- The index set of the product defining `a n`. -/
def F (n : ℕ) : Finset ℕ := (Finset.Icc 1 n).filter (fun k => 1 < Nat.gcd k n ∧ ¬ k ∣ n)

theorem pair_dvd {n k1 k2 : ℕ} (h1 : k1 ∈ F n) (h2 : k2 ∈ F n) (hne : k1 ≠ k2)
    (hd : n ∣ k1 * k2) : n ∣ a n := by
  have hsub : ({k1, k2} : Finset ℕ) ⊆ F n := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have h := Finset.prod_dvd_prod_of_subset _ _ (fun k => k) hsub
  rw [Finset.prod_pair hne] at h
  exact hd.trans h

theorem mem_F {n k d : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) (hd : 2 ≤ d) (hdk : d ∣ k) (hdn : d ∣ n)
    (hnd : ¬ k ∣ n) : k ∈ F n := by
  simp only [F, Finset.mem_filter, Finset.mem_Icc]
  refine ⟨⟨hk1, hkn⟩, ?_, hnd⟩
  have h1 : d ∣ Nat.gcd k n := Nat.dvd_gcd hdk hdn
  have hpos : 0 < Nat.gcd k n := Nat.gcd_pos_of_pos_left _ (by omega)
  have := Nat.le_of_dvd hpos h1
  omega

/-- If `x - 1 ∣ x` then `x ≤ 2`. -/
theorem pred_dvd {x : ℕ} (h : x - 1 ∣ x) : x ≤ 2 := by
  have h2 : x - 1 ∣ x - (x - 1) := Nat.dvd_sub h (dvd_refl _)
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · omega
  · rw [show x - (x - 1) = 1 by omega] at h2
    have := Nat.le_of_dvd one_pos h2
    omega

/-- If `x - 2 ∣ x` then `x ≤ 4`. -/
theorem pred2_dvd {x : ℕ} (h : x - 2 ∣ x) : x ≤ 4 := by
  by_contra hx
  have h2 : x - 2 ∣ x - (x - 2) := Nat.dvd_sub h (dvd_refl _)
  rw [show x - (x - 2) = 2 by omega] at h2
  have := Nat.le_of_dvd two_pos h2
  omega

theorem caseA {a b : ℕ} (ha : 3 ≤ a) (hab : a < b) : a * b ∣ OMA.S_oeis_a070251.a (a * b) := by
  have hb1 : a * (b - 1) + a = a * b := by
    rw [← Nat.mul_succ]; congr 1; omega
  have hb2 : (a - 1) * b + b = a * b := by
    rw [← Nat.succ_mul]; congr 1; omega
  have hab' : a ≤ a * b := Nat.le_mul_of_pos_right a (by omega)
  have hba' : b ≤ a * b := Nat.le_mul_of_pos_left b (by omega)
  have p1 : 1 ≤ a * (b - 1) := Nat.mul_pos (by omega) (by omega)
  have p2 : 1 ≤ (a - 1) * b := Nat.mul_pos (by omega) (by omega)
  refine pair_dvd (k1 := a * (b - 1)) (k2 := (a - 1) * b) ?_ ?_ ?_ ?_
  · refine mem_F p1 (by omega) (by omega : 2 ≤ a) (dvd_mul_right a _) (dvd_mul_right a b) ?_
    intro h
    have := pred_dvd (Nat.dvd_of_mul_dvd_mul_left (by omega : 0 < a) h)
    omega
  · refine mem_F p2 (by omega) (by omega : 2 ≤ b) (dvd_mul_left b _) (dvd_mul_left b a) ?_
    intro h
    have := pred_dvd (Nat.dvd_of_mul_dvd_mul_right (by omega : 0 < b) h)
    omega
  · intro h; omega
  · exact ⟨(a - 1) * (b - 1), by ring⟩

theorem caseSq {p : ℕ} (hp : 5 ≤ p) : p * p ∣ OMA.S_oeis_a070251.a (p * p) := by
  have e1 : p * (p - 1) + p = p * p := by rw [← Nat.mul_succ]; congr 1; omega
  have e2 : p * (p - 2) + 2 * p = p * p := by
    have : p - 2 + 2 = p := by omega
    calc p * (p - 2) + 2 * p = p * (p - 2 + 2) := by ring
      _ = p * p := by rw [this]
  have p1 : 1 ≤ p * (p - 1) := Nat.mul_pos (by omega) (by omega)
  have p2 : 1 ≤ p * (p - 2) := Nat.mul_pos (by omega) (by omega)
  refine pair_dvd (k1 := p * (p - 1)) (k2 := p * (p - 2)) ?_ ?_ ?_ ?_
  · refine mem_F p1 (by omega) (by omega : 2 ≤ p) (dvd_mul_right p _) (dvd_mul_right p p) ?_
    intro h
    have := pred_dvd (Nat.dvd_of_mul_dvd_mul_left (by omega : 0 < p) h)
    omega
  · refine mem_F p2 (by omega) (by omega : 2 ≤ p) (dvd_mul_right p _) (dvd_mul_right p p) ?_
    intro h
    have := pred2_dvd (Nat.dvd_of_mul_dvd_mul_left (by omega : 0 < p) h)
    omega
  · intro h
    have := Nat.eq_of_mul_eq_mul_left (by omega : 0 < p) h
    omega
  · exact ⟨(p - 1) * (p - 2), by ring⟩

end OMA.P_a070251

open OMA.P_a070251 in
theorem OMA.solution : OMA.R_oeis_a070251_R1.H3 := by
  intro n hn hnp hsemi
  have hn1 : n ≠ 1 := by omega
  set p := n.minFac with hpdef
  have hp : p.Prime := Nat.minFac_prime hn1
  have hpn : p ∣ n := Nat.minFac_dvd n
  have hsq : p ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnp
  obtain ⟨m, hm⟩ := hpn
  have hp2 := hp.two_le
  have hpm : p ≤ m := by
    by_contra h
    have : p * m < p * p := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
    nlinarith
  rcases Nat.lt_or_ge p 3 with h3 | h3
  · -- p = 2
    have hp2' : p = 2 := by omega
    rw [hp2'] at hm
    rcases Nat.even_or_odd m with ⟨m', hm'⟩ | hodd
    · -- n = 4 m'
      have hn4 : n = 4 * m' := by omega
      rcases Nat.lt_or_ge m' 5 with h5 | h5
      · have : m' = 3 ∨ m' = 4 := by omega
        rcases this with rfl | rfl
        · rw [hn4]; exact caseA (a := 3) (b := 4) (by norm_num) (by norm_num)
        · rw [hn4]; decide
      · rw [hn4]; exact caseA (a := 4) (b := m') (by norm_num) (by omega)
    · -- n = 2 m, m odd, hence composite
      have hm5 : 5 ≤ m := by omega
      have hmp : ¬ m.Prime := fun hmp => hsemi ⟨m, hmp, hodd, hm⟩
      have hm1 : m ≠ 1 := by omega
      set q := m.minFac with hqdef
      have hq : q.Prime := Nat.minFac_prime hm1
      obtain ⟨r, hr⟩ := Nat.minFac_dvd m
      have hq2 : q ≠ 2 := by
        intro h
        have : 2 ∣ m := by rw [← h]; exact Nat.minFac_dvd m
        exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr this)
      have hq3 : 3 ≤ q := by have := hq.two_le; omega
      have hsq' : q ^ 2 ≤ m := Nat.minFac_sq_le_self (by omega) hmp
      have hqr : q ≤ r := by
        by_contra h
        have : q * r < q * q := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
        rw [← hqdef] at hr
        nlinarith
      rw [← hqdef] at hr
      have : n = q * (2 * r) := by rw [hm, hr]; ring
      rw [this]
      exact caseA hq3 (by omega)
  · rcases Nat.lt_or_ge p m with hlt | hge
    · rw [hm]; exact caseA h3 hlt
    · have hpm' : m = p := by omega
      rw [hpm'] at hm
      have hp5 : 5 ≤ p := by
        by_contra h
        have : p = 3 ∨ p = 4 := by omega
        rcases this with h' | h'
        · rw [h'] at hm; omega
        · rw [h'] at hp; exact absurd hp (by decide)
      rw [hm]; exact caseSq hp5
