import OMAReductions.R_OeisA4290_conjecture_R1_H1_R1_H3_R1_H4_R1

/-!
A polynomial with binary decimal coefficients can be evaluated at a power
of ten by concatenating blocks. Seven such polynomials have integer roots
−2 through −8. Their reversals give witnesses for the reciprocal moduli.
An additional polynomial at −9 uses a tenth block consisting solely of 1.
This removes all divisors of the indicated families from the residual case.
-/
namespace OMA.R_OeisA4290_conjecture_R1_H1_R1_H3_R1_H4_R1_H4_R1

private theorem inherit_short {s k n v : ℕ} (hs : s < 9*k) (hv : n ∣ v)
    (w : ∃ m < 10^s, 0 < m ∧ v ∣ m ∧ ∀ d ∈ Nat.digits 10 m, d = 0 ∨ d = 1) :
    ∃ m < (10^(9*k)-1)/9, 0 < m ∧ n ∣ m ∧ ∀ d ∈ Nat.digits 10 m, d = 0 ∨ d = 1 := by
  obtain ⟨m,hbound,hpos,hd,hbits⟩ := w
  have hpow := Nat.pow_le_pow_right (by decide : 0 < 10) (show s+1 ≤ 9*k by omega)
  rw [pow_succ] at hpow
  exact ⟨m, by omega, hpos, hv.trans hd, hbits⟩

def H1 : Prop :=
  (∀ a j : ℕ, 2 ≤ a → a ≤ 8 → 5 ≤ j → ∀ flip : Bool,
    ∃ m < 10^(6*j), 0 < m ∧ (if flip then a*10^j+1 else 10^j+a) ∣ m ∧
      ∀ d ∈ Nat.digits 10 m, d = 0 ∨ d = 1) ∧
  (∀ j : ℕ, ∃ m < 10^(9*j+8), 0 < m ∧ 10^j+9 ∣ m ∧
      ∀ d ∈ Nat.digits 10 m, d = 0 ∨ d = 1)

def H2 : Prop :=
  ∀ k n : ℕ, 0 < n → n < 10 ^ k - 1 → 10 ^ 5 - 1 ≤ n → Nat.Coprime n 10 →
    (∀ t : ℕ, 0 < t → t ≤ k → ¬ n ∣ 10 ^ t - 1) →
    (∀ t : ℕ, 0 < t → t < 9 * k → ¬ 9 * n ∣ 10 ^ t - 1) →
    (8 ≤ k → ¬ n ∣ 10 ^ (k + 1) - 1) →
    (∀ a j : ℕ, 2 ≤ a → a ≤ 9 → 5 ≤ j → j ≤ k → ¬ n ∣ 10^j-a) →
    (∀ l : List ℕ, (∀ d ∈ l, d ≤ 1) → 0 < Nat.ofDigits 10 l → l.length ≤ k → ¬ n ∣ 10^l.length - 9*Nat.ofDigits 10 l) →
    (∀ l : List (Fin 3), 0 < l.length →
    let a := Nat.ofDigits 10 (l.map (fun d => if d = 0 then 0 else 1))
    let b := Nat.ofDigits 10 (l.map (fun d => if d = 2 then 1 else 0))
    1+9*a < 10^l.length → 2*l.length ≤ k → ¬ n ∣ 10^l.length * (1+9*a) + (1+9*b)) →
    (∀ d q j : ℕ, 0 < d → d ≤ 9 → 0 < q → q ≤ (10^j-1)/9 → d*q < 10^j-1 →
    (∀ x ∈ Nat.digits 10 q, x = 0 ∨ x = 1) → j ≤ k → ¬ n ∣ d*q) →
    (∀ a j : ℕ, 2 ≤ a → a ≤ 8 → 5 ≤ j → 6*j < 9*k →
      ¬ n ∣ 10^j+a ∧ ¬ n ∣ a*10^j+1) →
    (∀ j < k, ¬ n ∣ 10^j+9) →
    ∃ m < (10 ^ (9 * (k)) - 1) / 9, 0 < m ∧ (n) ∣ m ∧
      ∀ d ∈ Nat.digits 10 m, d = 0 ∨ d = 1


theorem main : H1 → H2 → OMA.R_OeisA4290_conjecture_R1_H1_R1_H3_R1_H4_R1.H4 := by
  intro near rest k n hn hlt hlarge hc hp hr hnxt hm hcomp htern hsc
  by_contra no
  apply no
  apply rest k n hn hlt hlarge hc hp hr hnxt hm hcomp htern hsc
  · intro a j ha hb hj size
    exact ⟨fun h => no (inherit_short size h (near.1 a j ha hb hj false)),
      fun h => no (inherit_short size h (near.1 a j ha hb hj true))⟩
  · intro j hj h
    exact no (inherit_short (by omega) h (near.2 j))

end OMA.R_OeisA4290_conjecture_R1_H1_R1_H3_R1_H4_R1_H4_R1
