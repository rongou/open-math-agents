import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H3_R4_H2_R2

open Finset

namespace OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R4_H2_R2_H2_R1

-- The largest admissible exponent gives the weakest progression modulus.
def H1 : Prop := ∀ L : ℕ, 19 ≤ L →
  let v := L.factorial.factorization 2
  let good := fun s : ℕ => Nat.log 2 (L + 1) ≤ s ∧ s - 1 ≤ v ∧
    L < 2 ^ (v - (s - 1)) ∧ 2 ^ s - 1 ∣ L.factorial
  ∃ s, good s ∧ ∀ t, good t → t ≤ s

-- Search on the progression using only the cofactor after stripping p.
def H2 : Prop := ∀ k s : ℕ, 17 ≤ k →
  (∃ x : ℕ, x.descFactorial (k + 1) ∣ x.centralBinom) →
  let L := k + 2
  let v := L.factorial.factorization 2
  let good := fun t : ℕ => Nat.log 2 (L + 1) ≤ t ∧ t - 1 ≤ v ∧
    L < 2 ^ (v - (t - 1)) ∧ 2 ^ t - 1 ∣ L.factorial
  good s → (∀ t, good t → t ≤ s) →
  ∃ n : ℕ, L ≤ n ∧
    (L.factorial / 2 ^ (s - 1) * ∏ p ∈ (Ioc (L / 2) L).filter Nat.Prime, p) ∣ n + 1 ∧
    ∀ p : ℕ, p.Prime → L < p → ∀ i < L, p ∣ n - i →
      let a := (n - i).factorization p
      let q := p ^ a
      let m := (n - i) / q
      p ^ a * m.factorial ^ 2 ∣
        p ^ (2 * i / p) * (2 * m + 2 * i / q).factorial

-- Legendre's formula split at the last digit of the stripped prime power.
def H3 : Prop := ∀ n i p : ℕ, i < n → i < p → p.Prime → p ∣ n - i →
  let a := (n - i).factorization p
  let q := p ^ a
  let m := (n - i) / q
  p ^ a * m.factorial ^ 2 ∣ p ^ (2 * i / p) * (2 * m + 2 * i / q).factorial →
  a ≤ ((Icc 1 (Nat.log p (2 * n))).filter (fun j => p ^ j ≤ 2 * (n % p ^ j))).card

theorem main : H1 → H2 → H3 → OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R4_H2_R2.H2 := by
  intro hmax hsearch hsplit k hk hprev
  obtain ⟨s, hs, hm⟩ := hmax (k + 2) (by omega)
  obtain ⟨n, hn, hd, hlocal⟩ := hsearch k s hk hprev hs hm
  refine ⟨s, n, hs.1, hs.2.1, hs.2.2.1, hs.2.2.2, hn, hd, ?_⟩
  intro p hp hlarge i hi hdiv
  exact hsplit n i p (by omega) (by omega) hp hdiv (hlocal p hp hlarge i hi hdiv)

end OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R4_H2_R2_H2_R1
