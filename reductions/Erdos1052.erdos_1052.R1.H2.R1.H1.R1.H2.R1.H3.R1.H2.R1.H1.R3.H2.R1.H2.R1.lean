import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R3_H2_R1

/-! The uniform shifted-five budget follows from a bound on the individual odd-seed
primes having an ordinary successor. Terminal primes need no separate size estimate.
Their product divides 4^h-1, since a terminal root p has p+1=2*5^(2k) and
25^h is -1 modulo p. Squarefreeness leaves exponential growth in the remaining
root product. The full balance then bounds the five-valuation in every partition.
The registered balance is due to adammcarter and MacChan1203, and the named
supplier partition is kaleidoKurt's reduction #54746.
https://github.com/lefttosolve2/open-math-agents/pull/54746
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R3_H2_R1_H2_R1

open scoped Classical

def H1 : Prop := ∀ n h : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p≠2 ∧ p^2 ∣ n ↔ p=5) → n.factorization 5=2*h → 2≤h →
    6^h < 2 * ∏ p ∈ ((25^h+1)/2).primeFactors.filter
      (fun p => ∃ r : ℕ, r.Prime ∧ r≠2 ∧ r≠5 ∧ r∣p+1), p


def H2 : Prop := ∀ q ∈ ([11,23,29,47,59] : List ℕ), ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) → 283 < n.factorization 5 →
    Even (n.factorization 5) →
    (∀ d, 3 ≤ d → d ≤ 283 → d ≠ 4 → n.factorization 5 % (2 * d) ≠ d) →
    (Odd (padicValNat 2 n) → ∀ d, d ∣ padicValNat 2 n → d % 6 = 1) →
    padicValNat 2 n % 14 ≠ 7 →
    (∀ r ∈ ({2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 32} : Finset ℕ),
      padicValNat 2 n % 2 ^ (r + 1) ≠ 2 ^ r) →
    (∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ 1 + 5 ^ n.factorization 5 → p % 3 = 1) →
    n.factorization 5 % 4 = 2 → 13 ∣ n → 7 ∣ n → padicValNat 2 n % 12 ≠ 6 →
    padicValNat 2 n % 4 = 2 →
    ¬ 3 ∣ padicValNat 2 n / 2 → ¬ 5 ∣ padicValNat 2 n / 2 →
    (∀ d : ℕ, d ∣ padicValNat 2 n / 2 → d % 8 = 1 ∨ d % 8 = 3) →
    n.factorization 5 % 668 ≠ 334 →
    q ∣ n →
    (∃ r : ℕ, r.Prime ∧ r ∣ n ∧ ∃ j : ℕ, r+1 = (6*j+4)*q) →
    ∀ p : ℕ, p.Prime → p ∣ (5 ^ n.factorization 5 + 1)/2 →
    (∃ r : ℕ, r.Prime ∧ r≠2 ∧ r≠5 ∧ r∣p+1) → p ≤ B


theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R3_H2_R1.H2 := by
  classical
  intro quantity bounded q hq
  obtain ⟨B,cap⟩ := bounded q hq
  let D := (B+1)^(B+1)
  refine ⟨4*D,?_⟩
  intro n perf simple large evenFive sieve oddB a14 aTwo seed e4 d13 d7 a12 a4 no3 no5 indices n334
    qn edge F G dis cover left right
  let h := n.factorization 5 / 2
  have eh : n.factorization 5 = 2*h := by dsimp [h]; omega
  have big : 2≤h := by omega
  let T := ((25^h+1)/2).primeFactors.filter (fun p => ∃r : ℕ, r.Prime ∧ r≠2 ∧ r≠5 ∧ r∣p+1)
  have product := quantity n h perf simple eh big
  change 6^h < 2*(∏p∈T,p) at product
  have powers : 5^n.factorization 5=25^h := by rw [eh,pow_mul]; rfl
  have pBound (p : ℕ) (pm : p∈T) : p≤B := by
    obtain ⟨mem,child⟩ := Finset.mem_filter.mp pm
    obtain ⟨prime,divs,_⟩ := Nat.mem_primeFactors.mp mem
    apply cap n perf simple large evenFive sieve oddB a14 aTwo seed e4 d13 d7 a12 a4 no3 no5 indices n334
      qn edge p prime _ child
    simpa [powers] using divs
  have inset : T ⊆ Finset.range (B+1) := fun p m => Finset.mem_range.mpr (Nat.lt_succ_of_le (pBound p m))
  have card : T.card ≤ B+1 := by simpa using Finset.card_le_card inset
  have p1 : (∏p∈T,p) ≤ D := by
    calc (∏p∈T,p) ≤ ∏ _p∈T,(B+1) := Finset.prod_le_prod' (fun p pm => (pBound p pm).trans (Nat.le_succ B))
         _ = (B+1)^T.card := by simp
         _ ≤ _ := Nat.pow_le_pow_right (Nat.succ_pos _) card
  have hle : h≤6^h := (Nat.lt_pow_self (by decide : 1<(6:ℕ))).le
  let P := (n.primeFactors.erase 2).filter (fun p => p∉({5}:Finset ℕ))
  obtain ⟨ps,nfive,E⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1.setup perf simple
  have each (p : ℕ) (m : p∈P) : p.Prime ∧ p≠5 :=
    ⟨(ps p m).1, by rintro rfl; exact nfive m⟩
  have total := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R3_H2_R1.value each (by decide : Nat.Prime 5)
    (by positivity : 0<(2^(padicValNat 2 n)+1)*(1+5^(n.factorization 5)))
    (by positivity : 0<2^(padicValNat 2 n+1)*5^(n.factorization 5)) E
  rw [OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R3_H2_R1.v5] at total
  change F∪G=P at cover
  have sub : F⊆P := fun p pm => cover ▸ Finset.mem_union_left G pm
  have part := Finset.sum_le_sum_of_subset_of_nonneg sub
    (by intros; exact Nat.zero_le _ : ∀ p∈P, p∉F → 0≤(p+1).factorization 5)
  change n.factorization 5 = _ + (∑p∈P,(p+1).factorization 5) at total
  omega


end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R3_H2_R1_H2_R1
