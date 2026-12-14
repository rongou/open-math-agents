import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R3_H2_R1_H2_R1_H3_R1
import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic

/-!
Follow the odd part of one plus the last prime. Its residue modulo 15 rules
out a unit, and its squarefreeness follows from the fixed balance. If it is
prime and still 223 modulo 480, it extends the chain to a smaller last vertex.
Thus it suffices to bound paths ending at a single prime leaving this class
or at a product of at least two distinct smaller support primes. When a single
exit remains 13 modulo 15, its next pure edge within that class is eightfold.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R3_H2_R1_H2_R1_H3_R1_H2_R1
open Nat Finset
open scoped BigOperators Classical

/-- A single exit prime, with only an eightfold pure continuation in residue 13. -/
def H1 : Prop := ∃ D : ℕ, ∀ m : ℕ, 0 < m → m % 2 = 0 → ∀ P : Finset ℕ,
    (∀ p ∈ P, p.Prime ∧ p ≠ 2) → 3 ∉ P → 41 ∈ P → 7 ∈ P →
    (2^m+1)*(1+3^764)*(∏ p ∈ P, (p+1)) = 2^(m+1)*3^764*∏ p ∈ P, p →
    ∀ L : ℕ, ∀ f : ℕ → ℕ, (∀ i ≤ L, f i ∈ P ∧ f i%480=223) →
    (∀ i < L, ∃ j : ℕ, 1+f i=2^j*f (i+1)) →
    let q := ordCompl[2] (1+f L)
    q ∈ P → q < f L → q%480≠223 →
    (q%15=7 ∨ q%15=11 ∨ q%15=13 ∨ q%15=14) →
    (q%15=13 → ∀ e z : ℕ, z%15=13 → 1+q=2^e*z → e=3) → L ≤ D

/-- A terminal odd part that is exactly a product of distinct smaller support primes. -/
def H2 : Prop := ∃ D : ℕ, ∀ m : ℕ, 0 < m → m % 2 = 0 → ∀ P : Finset ℕ,
    (∀ p ∈ P, p.Prime ∧ p ≠ 2) → 3 ∉ P → 41 ∈ P → 7 ∈ P →
    (2^m+1)*(1+3^764)*(∏ p ∈ P, (p+1)) = 2^(m+1)*3^764*∏ p ∈ P, p →
    ∀ L : ℕ, ∀ f : ℕ → ℕ, (∀ i ≤ L, f i ∈ P ∧ f i%480=223) →
    (∀ i < L, ∃ j : ℕ, 1+f i=2^j*f (i+1)) →
    let q := ordCompl[2] (1+f L)
    2 ≤ q.primeFactors.card → q=(∏ t∈q.primeFactors,t) →
    (∀ t∈q.primeFactors, t∈P ∧ t < f L) →
    (q%15=7 ∨ q%15=11 ∨ q%15=13 ∨ q%15=14) → L ≤ D

theorem odd_residue {p e q : ℕ} (stationary : p%480=223) (edge : 1+p=2^e*q) :
    q%15=7 ∨ q%15=11 ∨ q%15=13 ∨ q%15=14 := by
  have powers (j : ℕ) : 2^j%15=(if j%4=0 then 1 else if j%4=1 then 2 else if j%4=2 then 4 else 8) := by
    induction j with
    | zero => decide
    | succ j ih => rw [pow_succ,Nat.mul_mod,ih]; split_ifs <;> omega
  have val := congrArg (fun n : ℕ => n%15) edge
  change (1+p)%15=(2^e*q)%15 at val
  rw [Nat.mul_mod,powers] at val
  split_ifs at val <;> omega

theorem branch_count {q : ℕ} (big : 1 < q) (composite : ¬q.Prime)
    (prod : (∏ t∈q.primeFactors,t)=q) : 2 ≤ q.primeFactors.card := by
  by_contra! small
  by_cases zero : q.primeFactors.card=0
  · rw [card_eq_zero.mp zero,prod_empty] at prod
    omega
  · obtain ⟨t,eq⟩ := card_eq_one.mp (show q.primeFactors.card=1 by omega)
    have prime := Nat.prime_of_mem_primeFactors (show t∈q.primeFactors by rw [eq]; exact mem_singleton_self _)
    rw [eq,prod_singleton] at prod
    exact composite (prod ▸ prime)

set_option maxHeartbeats 600000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R3_H2_R1_H2_R1_H3_R1.H2 := by
  classical
  rintro ⟨A,single⟩ ⟨B,branch⟩
  refine ⟨max A B,?_⟩
  intro m pos even P primes no3 has41 has7 balance
  have shifted : (∏ p∈P,(p+1)) ∣ 2^(m+1)*3^764*(∏ p∈P,p) := by
    rw [←balance]
    exact dvd_mul_left _ _
  have nodeBudget (p : ℕ) (hp : p∈P) : 1+p ∣ 2^(m+1)*3^764*(∏ t∈P,t) := by
    simpa only [Nat.add_comm 1 p] using (dvd_prod_of_mem (fun t => t+1) hp).trans shifted
  have avoidCore (p : ℕ) (hp : p∈P) : ¬p∣3^764 := by
    intro dv
    have prime := (primes p hp).1
    have eq := (Nat.prime_dvd_prime_iff_eq prime Nat.prime_three).mp (prime.dvd_of_dvd_pow dv)
    exact no3 (eq ▸ hp)
  have nonsquare (p : ℕ) (hp : p∈P) : ¬p^2 ∣ 2^(m+1)*3^764*(∏ t∈P,t) :=
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R3_H2_R1_H2_R1.support_square_not_dvd
      (fun t ht => ⟨(primes t ht).1,(primes t ht).2,avoidCore t ht⟩) hp
  suffices bound : ∀ n L : ℕ, ∀ f : ℕ → ℕ, f L=n →
      (∀ i ≤ L,f i∈P ∧ f i%480=223) →
      (∀ i < L,∃ j : ℕ,1+f i=2^j*f (i+1)) → L ≤ max A B by
    intro L f member edges
    exact bound (f L) L f rfl member edges
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro L f last member edges
    obtain ⟨hp,stat⟩ := member L le_rfl
    let e := (1+f L).factorization 2
    let q := ordCompl[2] (1+f L)
    have edge : 1+f L=2^e*q := (Nat.ordProj_mul_ordCompl_eq_self (1+f L) 2).symm
    have cls := odd_residue stat edge
    have big : 1 < q := by
      have bound := Nat.mod_le q 15
      rcases cls with c|c|c|c <;> omega
    have twoFree : ¬2∣q := Nat.not_dvd_ordCompl Nat.prime_two (by omega : 1+f L≠0)
    have threeFree : ¬3∣q := by rcases cls with c|c|c|c <;> omega
    have five : 5 ≤ e := (Nat.prime_two.pow_dvd_iff_le_factorization (by omega : 1+f L≠0)).mp
      (show 32 ∣ 1+f L by omega)
    have mulBound := Nat.mul_le_mul_right q
      (Nat.pow_le_pow_right (by decide : 0 < 2) five)
    have smaller : q < f L := by omega
    have div : q ∣ 2^(m+1)*3^764*(∏ p∈P,p) :=
      (show q ∣ 1+f L by rw [edge]; exact dvd_mul_left ..).trans (nodeBudget _ hp)
    have cop := ((Nat.prime_two.coprime_iff_not_dvd.mpr twoFree).symm.pow_right (m+1)).mul_right
      ((Nat.prime_three.coprime_iff_not_dvd.mpr threeFree).symm.pow_right 764)
    have support : q∣∏ p∈P,p := cop.dvd_of_dvd_mul_left div
    have belongs {t : ℕ} (pr : t.Prime) (ht : t∣q) : t∈P := by
      obtain ⟨s,hs,factor⟩ := (pr.prime.dvd_finsetProd_iff id).mp (ht.trans support)
      exact ((Nat.prime_dvd_prime_iff_eq pr (primes s hs).1).mp factor).symm ▸ hs
    by_cases unary : q.Prime
    · have inP := belongs unary (dvd_refl _)
      by_cases stay : q%480=223
      · let g (i : ℕ) := if i≤L then f i else q
        have mem (i : ℕ) (hi : i≤L+1) : g i∈P ∧ g i%480=223 := by
          by_cases hi' : i≤L
          · simpa only [g,if_pos hi'] using member i hi'
          · simpa only [g,if_neg hi'] using And.intro inP stay
        have advance (i : ℕ) (hi : i < L+1) : ∃ j : ℕ,1+g i=2^j*g (i+1) := by
          by_cases before : i < L
          · simpa only [g,if_pos before.le,if_pos (show i+1≤L by omega)] using edges i before
          · have same : i=L := by omega
            subst i
            exact ⟨e,by simpa only [g,if_pos le_rfl,if_neg (show ¬L+1≤L by omega)] using edge⟩
        have longer := ih q (by omega) (L+1) g
          (by simp only [g,if_neg (show ¬L+1≤L by omega)]) mem advance
        omega
      · have exit (hq : q%15=13) (v z : ℕ) (hz : z%15=13) (next : 1+q=2^v*z) : v=3 := by
          have phase := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R3_H2_R1_H2_R1_H3_R1.exponent_class hq hz next
          by_contra! different
          exact stay (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R3_H2_R1_H2_R1_H3_R1.deep_source hq (by omega) next)
        exact (single m pos even P primes no3 has41 has7 balance L f member edges inP smaller stay cls exit).trans (le_max_left ..)
    · have squarefree : Squarefree q := Nat.squarefree_iff_prime_squarefree.mpr (by
        intro t pr bad
        have td := (dvd_mul_right t t).trans bad
        exact nonsquare _ (belongs pr td) ((show t^2∣q by simpa only [pow_two] using bad).trans div))
      have product := Nat.prod_primeFactors_of_squarefree squarefree
      have factors (t : ℕ) (ht : t∈q.primeFactors) : t∈P ∧ t < f L := by
        have dv := Nat.dvd_of_mem_primeFactors ht
        exact ⟨belongs (Nat.prime_of_mem_primeFactors ht) dv,(Nat.le_of_dvd (by omega) dv).trans_lt smaller⟩
      exact (branch m pos even P primes no3 has41 has7 balance L f member edges
        (branch_count big unary product) product.symm factors cls).trans (le_max_right ..)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R3_H2_R1_H2_R1_H3_R1_H2_R1
