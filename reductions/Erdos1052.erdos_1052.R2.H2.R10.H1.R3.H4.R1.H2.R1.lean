import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R3_H4_R1

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R3_H4_R1_H2_R1

/-- The largest remaining odd prime survives in the reduced denominator.
All odd prime divisors of a successor are smaller than its predecessor
when that predecessor is an odd prime. -/
def H1 : Prop :=
  ∀ (S : Finset ℕ) (h : S.Nonempty) (a b : ℕ), 0 < a → 0 < b →
    (∀ p ∈ S, p.Prime ∧ p ≠ 2) →
    a * (∏ p ∈ S, (p+1)) = b * (∏ p ∈ S, p) →
    (a / a.gcd b).primeFactors.max = ↑(S.max' h)

/-- Finiteness of exponents for which greedy cancellation reaches equality.
Each transition reads its prime from the current reduced denominator. -/
def H2 : Prop :=
  {r : ℕ | r.Prime ∧ 257 < r ∧ ∃ F : ℕ,
    257*F = 2^(8*r)+1 ∧ (∀ p ∈ F.primeFactors, 16*r ∣ p-1) ∧
    ∃ n : ℕ, Relation.ReflTransGen (fun x y : ℕ × ℕ => ∃ p : ℕ,
      (x.1 / x.1.gcd x.2).primeFactors.max = ↑p ∧
      p ∉ ({2,3,5,11,19,23,43,137,139,151,257,547,4831,9661} : Finset ℕ) ∧
      (y.1 / y.1.gcd y.2).primeFactors.max < ↑p ∧
      y = (x.1*(p+1),x.2*p))
      (F*2^25,2^(8*r)*173889) (n,n)}.Finite

lemma recover (largest : H1) (T : Finset ℕ)
    (allowed : ∀ p ∈ T, p.Prime ∧ p ∉ ({2,3,5,11,19,23,43,137,139,151,257,547,4831,9661} : Finset ℕ))
    (a b : ℕ) (bal : a * (∏ p ∈ T, (p+1)) = b * (∏ p ∈ T,p))
    (ap : 0 < a) (bp : 0 < b) : ∃ n : ℕ, Relation.ReflTransGen (fun x y : ℕ × ℕ => ∃ p : ℕ,
      (x.1 / x.1.gcd x.2).primeFactors.max = ↑p ∧
      p ∉ ({2,3,5,11,19,23,43,137,139,151,257,547,4831,9661} : Finset ℕ) ∧
      (y.1 / y.1.gcd y.2).primeFactors.max < ↑p ∧
      y = (x.1*(p+1),x.2*p))
      (a,b) (n,n) := by
  induction T using Finset.strongInductionOn generalizing a b
  rename_i T ih
  by_cases hn : T.Nonempty
  · let p := T.max' hn
    have hp : p ∈ T := T.max'_mem hn
    have hmax := largest T hn a b ap bp (fun q hq =>
      ⟨(allowed q hq).1, fun e => (allowed q hq).2 (by simp [e])⟩) bal
    rw [← Finset.mul_prod_erase T _ hp, ← Finset.mul_prod_erase T (fun q => q) hp] at bal
    rw [← Nat.mul_assoc, ← Nat.mul_assoc] at bal
    have pp := (allowed p hp).1.pos
    have drop : ((a*(p+1)) / (a*(p+1)).gcd (b*p)).primeFactors.max < ↑p := by
      by_cases ne : (T.erase p).Nonempty
      · rw [largest (T.erase p) ne _ _ (by positivity) (by positivity) (fun q hq => by
          have h := allowed q (Finset.mem_of_mem_erase hq)
          exact ⟨h.1,fun e => h.2 (by simp [e])⟩) bal]
        apply WithBot.coe_lt_coe.mpr
        have hm := (T.erase p).max'_mem ne
        exact lt_of_le_of_ne (T.le_max' _ (Finset.mem_of_mem_erase hm)) (Finset.ne_of_mem_erase hm)
      · have eq := bal
        rw [Finset.not_nonempty_iff_eq_empty.mp ne] at eq
        simp only [Finset.prod_empty,mul_one] at eq
        simp [eq,Nat.div_self (by positivity : 0 < b*p)]
    obtain ⟨n,steps⟩ := ih (T.erase p) (Finset.erase_ssubset hp)
      (fun q hq => allowed q (Finset.mem_of_mem_erase hq)) _ _ bal
      (by positivity) (by positivity)
    exact ⟨n,steps.head ⟨p,hmax,(allowed p hp).2,drop,rfl⟩⟩
  · rw [Finset.not_nonempty_iff_eq_empty.mp hn] at bal
    simp only [Finset.prod_empty,mul_one] at bal
    subst b
    exact ⟨a,.refl⟩

set_option maxRecDepth 10000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R3_H4_R1.H2 := by
  intro largest finite
  apply finite.subset
  rintro r ⟨pr,hr,F,T,hF,order,allowed,bal⟩
  refine ⟨pr,hr,F,hF,order,?_⟩
  have posF : 0 < F := by
    by_contra! hz
    simp [Nat.eq_zero_of_le_zero hz] at hF
  exact recover largest T allowed _ _ bal (by positivity) (by positivity)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R3_H4_R1_H2_R1
