import OMAReductions.R_oeis_a166945_R1

/-!
Shevelev calls m a fundamental point when a(m) = 2m. His main-increment
conjecture localizes records at m+3. His twin-prime observation concerns
the two neighbors of m (arXiv:0911.5478, Introduction).
-/
namespace OMA.R_oeis_a166945_R1_H2_R1
open OMA.S_oeis_a166945

/-- Each large record is the main increment after a fundamental point divisible by six. -/
def H1 : Prop :=
  ∀ n : ℕ, 200 < n → (∀ k : ℕ, 2 ≤ k → k < n → diff k < diff n) → 5 < diff n →
    ∃ m : ℕ, 6 ∣ m ∧ a m = 2 * m ∧ n = m + 3

/-- Fundamental points divisible by six in this range lie between twin primes. -/
def H2 : Prop :=
  ∀ m : ℕ, 197 < m → 6 ∣ m → a m = 2 * m → (m-1).Prime ∧ (m+1).Prime

theorem recurrence {n : ℕ} (hn : 2 ≤ n) :
    a n = a (n-1) + (if Even n then n else n-2).gcd (a (n-1)) := by
  rcases n with _|_|k <;> first | omega | rfl

theorem main_increment {m : ℕ} (hm : 4 ≤ m) (six : 6 ∣ m) (fund : a m = 2 * m) :
    diff (m+3) = m+1 := by
  obtain ⟨t, ht⟩ := six
  have g1 : (m-1).gcd (2*m) = 1 := by
    rw [show 2*m = 2+2*(m-1) by omega, Nat.gcd_add_mul_right_right, Nat.gcd_comm, Nat.gcd_rec,
      show (m-1)%2 = 1 by omega]
    decide
  have g2 : (m+2).gcd (2*m+1) = 1 := by
    rw [show 2*m+1 = (m-1)+(m+2) by omega, Nat.gcd_add_self_right, Nat.gcd_comm,
      show m+2 = 3+(m-1) by omega, Nat.gcd_add_self_right, Nat.gcd_comm, Nat.gcd_rec,
      show (m-1)%3 = 2 by omega]
    decide
  have odd1 : ¬Even (m+1) := fun h => by have := Nat.even_iff.mp h; omega
  have even2 : Even (m+2) := Nat.even_iff.mpr (by omega)
  have odd3 : ¬Even (m+3) := fun h => by have := Nat.even_iff.mp h; omega
  have one := recurrence (n:=m+1) (by omega)
  simp only [Nat.add_sub_cancel,if_neg odd1,show m+1-2 = m-1 by omega,fund,g1] at one
  have two := recurrence (n:=m+2) (by omega)
  simp only [show m+2-1 = m+1 by omega,if_pos even2,one,g2] at two
  have three := recurrence (n:=m+3) (by omega)
  have last : (m+1).gcd (2*m+1+1) = m+1 := Nat.gcd_eq_left ⟨2,by omega⟩
  simp only [show m+3-1 = m+2 by omega,show m+3-2 = m+1 by omega,if_neg odd3,two,last] at three
  unfold diff
  rw [three,show m+3-1 = m+2 by omega,two]
  omega

theorem main : H1 → H2 → OMA.R_oeis_a166945_R1.H2 := by
  intro locate twins n large _ record jump
  obtain ⟨m,six,fund,rfl⟩ := locate n large record jump
  obtain ⟨p,q⟩ := twins m (by omega) six fund
  rw [main_increment (by omega) six fund,show m+1-2 = m-1 by omega]
  exact ⟨q,p⟩

end OMA.R_oeis_a166945_R1_H2_R1
