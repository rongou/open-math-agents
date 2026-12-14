import OMAStatements.S_mo_106359

open OMA.S_mo_106359

namespace OMA.P_mo_106359

def m0 (r : ℕ) : ℤ := if r = 7 then -1 else -3
def m1 (r : ℕ) : ℤ := if r = 19 then -1 else 1
def m2 (r : ℕ) : ℤ := if r = 7 then 1 else if r = 19 then 3 else 0
def m3 (r : ℕ) : ℤ := if r = 7 then -1 else if r = 11 then 2 else if r = 19 then 1 else 0

def hSmall (p : ℕ) : ℕ :=
  ((Finset.range 6 ×ˢ Finset.range 6 ×ˢ Finset.range 2).filter (fun t =>
    1 ≤ t.1 ∧ 4 * t.1 ∣ t.2.1 ^ 2 + p ∧ t.2.1 ≤ t.1 ∧ t.1 ≤ (t.2.1 ^ 2 + p) / (4 * t.1) ∧
      (t.2.2 = 0 ∨ (0 < t.2.1 ∧ t.2.1 ≠ t.1 ∧ t.1 ≠ (t.2.1 ^ 2 + p) / (4 * t.1))))).card

lemma h_eq_hSmall (p : ℕ) (hp1 : 5 ≤ p) (hp2 : p < 100) : h p = hSmall p := by
  unfold h hSmall
  congr 1
  ext ⟨a, B, s⟩
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  constructor
  · rintro ⟨⟨_, _, hs⟩, ha1, hdvd, hBa, hac, hcond⟩
    have h4a : 0 < 4 * a := by omega
    have hmul : a * (4 * a) ≤ B ^ 2 + p := (Nat.le_div_iff_mul_le h4a).mp hac
    have hB2 : B ^ 2 ≤ a ^ 2 := Nat.pow_le_pow_left hBa 2
    have ha6 : a < 6 := by nlinarith
    have hB6 : B < 6 := by omega
    exact ⟨⟨ha6, hB6, hs⟩, ha1, hdvd, hBa, hac, hcond⟩
  · rintro ⟨⟨ha6, hB6, hs⟩, ha1, hdvd, hBa, hac, hcond⟩
    exact ⟨⟨by omega, by omega, hs⟩, ha1, hdvd, hBa, hac, hcond⟩

set_option maxRecDepth 100000 in
lemma prime_cases (p : ℕ) (hp : p.Prime) (h4 : p % 4 = 3) (h3 : p ≠ 3) (h100 : p < 100) :
    p = 7 ∨ p = 11 ∨ p = 19 ∨ p = 23 ∨ p = 31 ∨ p = 43 ∨
    p = 47 ∨ p = 59 ∨ p = 67 ∨ p = 71 ∨ p = 79 ∨ p = 83 := by
  have h : ∀ q ∈ Finset.range 100, q % 4 = 3 → q ≠ 3 → q.Prime →
      q = 7 ∨ q = 11 ∨ q = 19 ∨ q = 23 ∨ q = 31 ∨ q = 43 ∨
      q = 47 ∨ q = 59 ∨ q = 67 ∨ q = 71 ∨ q = 79 ∨ q = 83 := by
    decide
  exact h p (Finset.mem_range.mpr h100) h4 h3 hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
lemma check_all (p : ℕ)
    (hp : p = 7 ∨ p = 11 ∨ p = 19 ∨ p = 23 ∨ p = 31 ∨ p = 43 ∨
          p = 47 ∨ p = 59 ∨ p = 67 ∨ p = 71 ∨ p = 79 ∨ p = 83) :
    Sig p 1 2 1 1 = m0 (p % 8) * hSmall p ∧
    Sig p 0 1 1 6 = m1 (p % 24) * hSmall p ∧
    Sig p 1 6 1 3 = m2 (p % 24) * hSmall p ∧
    Sig p 1 3 1 2 = m3 (p % 24) * hSmall p := by
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    decide

end OMA.P_mo_106359

theorem OMA.solution : type_of% @OMA.S_mo_106359.main := by
  refine ⟨OMA.P_mo_106359.m0, OMA.P_mo_106359.m1, OMA.P_mo_106359.m2, OMA.P_mo_106359.m3, ?_⟩
  intro p hp h4 h3 h100
  have hcases := OMA.P_mo_106359.prime_cases p hp h4 h3 h100
  have hp5 : 5 ≤ p := by omega
  rw [OMA.P_mo_106359.h_eq_hSmall p hp5 h100]
  exact OMA.P_mo_106359.check_all p hcases
