import OMAReductions.R_oeis_a387060_R1

/-!
Write m=qk+r with r<k. If a prime neighbor p of 16·3^k divides 9^m−1,
then 3^r equals either 16^q or its negative modulo p. When 16^q ≤ 3^k,
both their sum and absolute difference are smaller than p. The integers are
distinct by parity when q>0, and by r=m>0 when q=0. Thus every exponent of a
prime pair passes all the stated period tests, including every m for which
3⌊m/k⌋ ≤ k because 16<27. The window of periods grows quadratically with k.
Reducing the exponent modulo m then makes each test periodic.
OEIS A387060 records the conjecture and the earlier numerical search.
-/

namespace OMA.R_oeis_a387060_R1_H2_R1

def H1 : Prop := ∀ k : ℕ, k ≤ 10000 → (k%60=21 ∨ k%60=33 ∨ k%60=45) →
    ¬ (Nat.Prime (16*3^k+1) ∧ Nat.Prime (16*3^k-1))

def H2 : Prop := ∀ k m : ℕ, 0 < k → 0 < m → 16^(m/k) ≤ 3^k →
    Nat.Prime (16*3^k+1) → Nat.Prime (16*3^k-1) →
    Nat.Coprime (9^m-1) (256*9^(k%m)-1)

def H3 : Prop := ∀ k : ℕ, 10000 < k → (k%60=21 ∨ k%60=33 ∨ k%60=45) →
    (∀ m : ℕ, 0 < m → 16^(m/k) ≤ 3^k → Nat.Coprime (9^m-1) (256*9^(k%m)-1)) →
    ¬ (Nat.Prime (16*3^k+1) ∧ Nat.Prime (16*3^k-1))

theorem main : H1 → H2 → H3 → OMA.R_oeis_a387060_R1.H2 := by
  intro hsmall hperiod hremaining k hr twin
  by_cases hk : k ≤ 10000
  · exact hsmall k hk hr twin
  · exact hremaining k (by omega) hr (fun m hm hs =>
      hperiod k m (by omega) hm hs twin.1 twin.2) twin

end OMA.R_oeis_a387060_R1_H2_R1
