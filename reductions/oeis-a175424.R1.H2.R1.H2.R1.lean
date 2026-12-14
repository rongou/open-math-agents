import OMAReductions.R_oeis_a175424_R1_H2_R1
import Mathlib

/-!
Split the digit-power tail by base and remove three congruence classes.
Source: https://oeis.org/A175424
-/
namespace OMA.R_oeis_a175424_R1_H2_R1_H2_R1
open OMA.S_oeis_a175424


private lemma ones (ds : List ℕ) : ds.foldl (· ^ ·) 1 = 1 := by
  induction ds with
  | nil => rfl
  | cons x xs ih => simpa [List.foldl_cons] using ih

private lemma zero_digit (n : ℕ) (hn : 1000 ≤ n)
    (hr : n % 1000 = 24 ∨ n % 1000 = 49 ∨ n % 1000 = 807) : step n = 1 := by
  have h : n % 10 = 4 ∧ n/10 % 10 = 2 ∧ n/10/10 % 10 = 0 ∨
           n % 10 = 9 ∧ n/10 % 10 = 4 ∧ n/10/10 % 10 = 0 ∨
           n % 10 = 7 ∧ n/10 % 10 = 0 ∧ n/10/10 % 10 = 8 := by
    rcases hr with r | r | r
    · left; exact ⟨by omega,by omega,by omega⟩
    · right; left; exact ⟨by omega,by omega,by omega⟩
    · right; right; exact ⟨by omega,by omega,by omega⟩
  unfold step
  rw [Nat.digits_def' (by decide : 1 < 10) (show 0 < n by omega),
      Nat.digits_def' (by decide : 1 < 10) (show 0 < n/10 by omega),
      Nat.digits_def' (by decide : 1 < 10) (show 0 < n/10/10 by omega)]
  rcases h with ⟨h₀,h₁,h₂⟩ | ⟨h₀,h₁,h₂⟩ | ⟨h₀,h₁,h₂⟩ <;>
    simp [h₀,h₁,h₂,List.foldl_cons,ones]

private lemma stable (b r v : ℕ) (start : b^r % 1000 = v)
    (advance : v * (b^100 % 1000) % 1000 = v) (k : ℕ) :
    b^(r+100*k) % 1000 = v := by
  induction k with
  | zero => simpa using start
  | succ k ih =>
    rw [show r+100*(k+1) = (r+100*k)+100 by omega, pow_add, Nat.mul_mod, ih]
    exact advance

private lemma step_one (b e : ℕ)
    (h : (b = 2 ∧ e%100 = 10) ∨ (b = 3 ∧ e%100 = 10) ∨ (b = 7 ∧ e%100 = 5)) :
    step (b^e) = 1 := by
  rcases h with ⟨rfl,r⟩ | ⟨rfl,r⟩ | ⟨rfl,r⟩
  · have he : e = 10 + 100 * (e/100) := by omega
    have lo : 2^10 ≤ 2^e := Nat.pow_le_pow_right (by decide) (by omega)
    apply zero_digit _ (by norm_num at lo ⊢; omega)
    have residue := stable 2 10 24 (by decide) (by decide) (e/100)
    exact (Or.inl) (by simpa only [← he] using residue)
  · have he : e = 10 + 100 * (e/100) := by omega
    have lo : 3^10 ≤ 3^e := Nat.pow_le_pow_right (by decide) (by omega)
    apply zero_digit _ (by norm_num at lo ⊢; omega)
    have residue := stable 3 10 49 (by decide) (by decide) (e/100)
    exact (fun h => Or.inr (Or.inl h)) (by simpa only [← he] using residue)
  · have he : e = 5 + 100 * (e/100) := by omega
    have lo : 7^5 ≤ 7^e := Nat.pow_le_pow_right (by decide) (by omega)
    apply zero_digit _ (by norm_num at lo ⊢; omega)
    have residue := stable 7 5 807 (by decide) (by decide) (e/100)
    exact (fun h => Or.inr (Or.inr h)) (by simpa only [← he] using residue)

/-- The remaining base-two exponents. -/
def H1 : Prop := ∀ e : ℕ, ¬ 2500 ∣ e → e % 100 ≠ 10 → (0 < e ∧ ∀ p : ℕ, p.Prime → p ∣ e → p ≤ 7) →
  (∃ k : ℕ, step^[k] (2^e) < 10) → ∃ k ≤ 3, step^[k] (2^e) < 10

/-- The remaining base-three and base-seven exponents. -/
def H2 : Prop := ∀ b e : ℕ, (b = 3 ∨ b = 7) → ¬ 100 ∣ e → ¬ ((b = 3 ∧ e % 100 = 10) ∨ (b = 7 ∧ e % 100 = 5)) → (0 < e ∧ ∀ p : ℕ, p.Prime → p ∣ e → p ≤ 7) →
  (∃ k : ℕ, step^[k] (b^e) < 10) → ∃ k ≤ 3, step^[k] (b^e) < 10


theorem main : H1 → H2 → OMA.R_oeis_a175424_R1_H2_R1.H2 := by
  intro two others b e cases positive smooth reaches
  have easy (h : (b = 2 ∧ e%100 = 10) ∨ (b = 3 ∧ e%100 = 10) ∨ (b = 7 ∧ e%100 = 5)) :
      ∃ k ≤ 3, step^[k] (b^e) < 10 := by
    refine ⟨1,by decide,?_⟩
    simpa [step_one b e h]
  rcases cases with ⟨hb,hex⟩ | ⟨hb,hex⟩
  · by_cases r : e % 100 = 10
    · exact easy (Or.inl ⟨hb,r⟩)
    · subst b; exact two e hex r ⟨positive,smooth⟩ reaches
  · by_cases r : (b = 3 ∧ e%100 = 10) ∨ (b = 7 ∧ e%100 = 5)
    · exact easy (Or.inr r)
    · exact others b e hb hex r ⟨positive,smooth⟩ reaches

end OMA.R_oeis_a175424_R1_H2_R1_H2_R1
