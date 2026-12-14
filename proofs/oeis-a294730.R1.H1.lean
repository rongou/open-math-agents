import OMAReductions.R_oeis_a294730_R1
import Mathlib

namespace A294730Shape

theorem arith (X Y R n : ℕ) (hn : n.Prime) (hX : 2 ≤ X) (hY : 2 ≤ Y)
    (h : X * (Y * R) = 2 * n) : R = 1 ∧ ((X = 2 ∧ Y = n) ∨ (X = n ∧ Y = 2)) := by
  have hnpos := hn.pos
  have hdvd : n ∣ X * (Y * R) := ⟨2, by rw [h, mul_comm]⟩
  rcases (Nat.Prime.dvd_mul hn).mp hdvd with hX' | hYR
  · obtain ⟨t, rfl⟩ := hX'
    have e : n * (t * (Y * R)) = n * 2 := by
      calc n * (t * (Y * R)) = n * t * (Y * R) := by ring
        _ = 2 * n := h
        _ = n * 2 := by ring
    have h' : t * (Y * R) = 2 := Nat.eq_of_mul_eq_mul_left hnpos e
    have d1 : t ∣ 2 := ⟨Y * R, h'.symm⟩
    have d2 : Y ∣ 2 := ⟨t * R, by rw [← h']; ring⟩
    have d3 : R ∣ 2 := ⟨t * Y, by rw [← h']; ring⟩
    have b1 := Nat.le_of_dvd (by norm_num) d1
    have b2 := Nat.le_of_dvd (by norm_num) d2
    have b3 := Nat.le_of_dvd (by norm_num) d3
    clear d1 d2 d3 hdvd
    interval_cases t <;> interval_cases Y <;> interval_cases R <;> omega
  · rcases (Nat.Prime.dvd_mul hn).mp hYR with hY' | hR'
    · obtain ⟨t, rfl⟩ := hY'
      have e : n * (X * (t * R)) = n * 2 := by
        calc n * (X * (t * R)) = X * (n * t * R) := by ring
          _ = 2 * n := h
          _ = n * 2 := by ring
      have h' : X * (t * R) = 2 := Nat.eq_of_mul_eq_mul_left hnpos e
      have d1 : X ∣ 2 := ⟨t * R, h'.symm⟩
      have d2 : t ∣ 2 := ⟨X * R, by rw [← h']; ring⟩
      have d3 : R ∣ 2 := ⟨X * t, by rw [← h']; ring⟩
      have b1 := Nat.le_of_dvd (by norm_num) d1
      have b2 := Nat.le_of_dvd (by norm_num) d2
      have b3 := Nat.le_of_dvd (by norm_num) d3
      clear d1 d2 d3 hdvd hYR
      interval_cases X <;> interval_cases t <;> interval_cases R <;> omega
    · obtain ⟨t, rfl⟩ := hR'
      have e : n * (X * (Y * t)) = n * 2 := by
        calc n * (X * (Y * t)) = X * (Y * (n * t)) := by ring
          _ = 2 * n := h
          _ = n * 2 := by ring
      have h' : X * (Y * t) = 2 := Nat.eq_of_mul_eq_mul_left hnpos e
      have d1 : X ∣ 2 := ⟨Y * t, h'.symm⟩
      have d2 : Y ∣ 2 := ⟨X * t, by rw [← h']; ring⟩
      have d3 : t ∣ 2 := ⟨X * Y, by rw [← h']; ring⟩
      have b1 := Nat.le_of_dvd (by norm_num) d1
      have b2 := Nat.le_of_dvd (by norm_num) d2
      have b3 := Nat.le_of_dvd (by norm_num) d3
      clear d1 d2 d3 hdvd hYR
      interval_cases X <;> interval_cases Y <;> interval_cases t <;> omega

end A294730Shape

theorem OMA.solution : OMA.R_oeis_a294730_R1.H1 := by
  intro m n hm h6 hn hc
  have hm0 : m ≠ 0 := by omega
  have h2d : 2 ∣ m := dvd_trans (by norm_num) h6
  have h3d : 3 ∣ m := dvd_trans (by norm_num) h6
  have h2 : 2 ∈ m.primeFactors := Nat.Prime.mem_primeFactors Nat.prime_two h2d hm0
  have h3 : 3 ∈ m.primeFactors.erase 2 :=
    Finset.mem_erase.mpr ⟨by decide, Nat.Prime.mem_primeFactors Nat.prime_three h3d hm0⟩
  have ha : 0 < m.factorization 2 := Nat.prime_two.factorization_pos_of_dvd hm0 h2d
  have hb : 0 < m.factorization 3 := Nat.prime_three.factorization_pos_of_dvd hm0 h3d
  have e1 : (m.factorization 2 + 1) * ∏ x ∈ m.primeFactors.erase 2, (m.factorization x + 1)
      = ∏ x ∈ m.primeFactors, (m.factorization x + 1) :=
    Finset.mul_prod_erase _ (fun x => m.factorization x + 1) h2
  have e2 : (m.factorization 3 + 1) *
      ∏ x ∈ (m.primeFactors.erase 2).erase 3, (m.factorization x + 1)
      = ∏ x ∈ m.primeFactors.erase 2, (m.factorization x + 1) :=
    Finset.mul_prod_erase _ (fun x => m.factorization x + 1) h3
  have hc' : (m.factorization 2 + 1) * ((m.factorization 3 + 1) *
      ∏ x ∈ (m.primeFactors.erase 2).erase 3, (m.factorization x + 1)) = 2 * n := by
    rw [← hc, Nat.card_divisors hm0, ← e1, ← e2]
  obtain ⟨hR1, hcase⟩ := A294730Shape.arith _ _ _ n hn (by omega) (by omega) hc'
  have hs : ∀ p ∈ (m.primeFactors.erase 2).erase 3, False := by
    intro p hp
    have hdv : m.factorization p + 1 ∣
        ∏ x ∈ (m.primeFactors.erase 2).erase 3, (m.factorization x + 1) :=
      Finset.dvd_prod_of_mem (fun x => m.factorization x + 1) hp
    rw [hR1] at hdv
    have hpm : p ∈ m.primeFactors := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp)
    have hpos : 0 < m.factorization p :=
      (Nat.prime_of_mem_primeFactors hpm).factorization_pos_of_dvd hm0
        (Nat.dvd_of_mem_primeFactors hpm)
    have := Nat.le_of_dvd one_pos hdv
    omega
  have hm_eq : m = 2 ^ (m.factorization 2) * 3 ^ (m.factorization 3) := by
    refine Nat.eq_of_factorization_eq hm0 (by positivity) ?_
    intro p
    rw [Nat.factorization_mul (a := 2 ^ m.factorization 2) (b := 3 ^ m.factorization 3)
        (by positivity) (by positivity),
      Nat.Prime.factorization_pow Nat.prime_two, Nat.Prime.factorization_pow Nat.prime_three]
    by_cases h2p : p = 2
    · subst h2p
      simp [Finsupp.single_apply]
    by_cases h3p : p = 3
    · subst h3p
      simp [Finsupp.single_apply]
    have hz : m.factorization p = 0 := by
      by_contra hne
      have hpm : p ∈ m.primeFactors := by
        rw [← Nat.support_factorization]
        exact Finsupp.mem_support_iff.mpr hne
      exact hs p (Finset.mem_erase.mpr ⟨h3p, Finset.mem_erase.mpr ⟨h2p, hpm⟩⟩)
    rw [hz, Finsupp.add_apply, Finsupp.single_apply, Finsupp.single_apply, if_neg, if_neg] <;>
      omega
  rcases hcase with ⟨hX, hY⟩ | ⟨hX, hY⟩
  · right
    have ea : m.factorization 2 = 1 := by omega
    have eb : m.factorization 3 = n - 1 := by omega
    rw [hm_eq, ea, eb]
    ring
  · left
    have ea : m.factorization 2 = n - 1 := by omega
    have eb : m.factorization 3 = 1 := by omega
    rw [hm_eq, ea, eb]
    ring
