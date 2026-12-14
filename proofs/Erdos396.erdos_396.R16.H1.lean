import OMAReductions.R_Erdos396_erdos_396_R16
import Mathlib

-- READY step Erdos396.erdos_396.R16.H1 | PR 95777 | by LB3 (claude-code, claude-opus-5-5)

namespace LB3e396r16

theorem ident (k n : ℕ) (hkn : k < n) :
    (n + k + 1).descFactorial (k + 1) * (2 * n).choose (n + k + 1) =
      n.descFactorial (k + 1) * n.centralBinom := by
  have e1 : n + k + 1 - (k + 1) = n := by omega
  have e2 : 2 * n - (n + k + 1) = n - (k + 1) := by omega
  have e3 : 2 * n - n = n := by omega
  have h1 := Nat.factorial_mul_descFactorial (show k + 1 ≤ n + k + 1 by omega)
  have h2 := Nat.choose_mul_factorial_mul_factorial (show n + k + 1 ≤ 2 * n by omega)
  have h3 := Nat.factorial_mul_descFactorial (show k + 1 ≤ n by omega)
  have h4 := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2 * n by omega)
  rw [e1] at h1
  rw [e2] at h2
  rw [e3, ← Nat.centralBinom_eq_two_mul_choose] at h4
  apply Nat.eq_of_mul_eq_mul_right
    (show 0 < n.factorial * (n - (k + 1)).factorial by positivity)
  calc (n + k + 1).descFactorial (k + 1) * (2 * n).choose (n + k + 1) *
        (n.factorial * (n - (k + 1)).factorial)
      = (2 * n).choose (n + k + 1) * (n.factorial * (n + k + 1).descFactorial (k + 1)) *
          (n - (k + 1)).factorial := by ring
    _ = (2 * n).factorial := by rw [h1, h2]
    _ = n.centralBinom * n.factorial * n.factorial := h4.symm
    _ = n.centralBinom * n.factorial * ((n - (k + 1)).factorial * n.descFactorial (k + 1)) := by
        rw [h3]
    _ = n.descFactorial (k + 1) * n.centralBinom * (n.factorial * (n - (k + 1)).factorial) := by
        ring

theorem pdiv (k n : ℕ) (hkn : k < n)
    (hid : (n + k + 1).descFactorial (k + 1) * (2 * n).choose (n + k + 1) =
      n.descFactorial (k + 1) * n.centralBinom) :
    ∀ p e : ℕ, p.Prime → 2 * k + 1 < p → p ^ e ∣ n.descFactorial (k + 1) →
      p ^ e ∣ (2 * n).choose (n + k + 1) ∧
      (p ^ e ∣ n.centralBinom ↔ p ^ e ∣ n.centralBinom - (2 * n).choose (n + k + 1)) := by
  intro p e hp hpk hdiv
  have hcop : Nat.Coprime (p ^ e) ((n + k + 1).descFactorial (k + 1)) := by
    rcases Nat.eq_zero_or_pos e with rfl | he
    · simp
    · apply Nat.Coprime.pow_left
      rw [Nat.Prime.coprime_iff_not_dvd hp]
      intro hd
      have hd0 : p ∣ n.descFactorial (k + 1) :=
        (dvd_pow_self p he.ne').trans hdiv
      rw [Nat.descFactorial_eq_prod_range] at hd hd0
      obtain ⟨i0, hi0, h0⟩ := (Prime.dvd_finsetProd_iff hp.prime _).1 hd0
      obtain ⟨i1, hi1, h1⟩ := (Prime.dvd_finsetProd_iff hp.prime _).1 hd
      rw [Finset.mem_range] at hi0 hi1
      have h3 : p ∣ (n + k + 1 - i1) - (n - i0) := Nat.dvd_sub h1 h0
      have h4 : (n + k + 1 - i1) - (n - i0) = k + 1 - i1 + i0 := by omega
      rw [h4] at h3
      have h5 := Nat.le_of_dvd (by omega) h3
      omega
  have ha : p ^ e ∣ (2 * n).choose (n + k + 1) :=
    hcop.dvd_of_dvd_mul_left (hid ▸ hdiv.mul_right _)
  refine ⟨ha, fun h => Nat.dvd_sub h ha, fun h => ?_⟩
  have := dvd_add h ha
  rwa [Nat.sub_add_cancel (Nat.choose_le_centralBinom _ _)] at this

theorem H1 : ∀ (k n : ℕ), k < n →
    (n + k + 1).descFactorial (k + 1) * (2 * n).choose (n + k + 1) =
      n.descFactorial (k + 1) * n.centralBinom ∧
    (∀ p e : ℕ, p.Prime → 2 * k + 1 < p → p ^ e ∣ n.descFactorial (k + 1) →
      p ^ e ∣ (2 * n).choose (n + k + 1) ∧
      (p ^ e ∣ n.centralBinom ↔ p ^ e ∣ n.centralBinom - (2 * n).choose (n + k + 1))) :=
  fun k n hkn => ⟨ident k n hkn, pdiv k n hkn (ident k n hkn)⟩

end LB3e396r16

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R16.H1 := LB3e396r16.H1
