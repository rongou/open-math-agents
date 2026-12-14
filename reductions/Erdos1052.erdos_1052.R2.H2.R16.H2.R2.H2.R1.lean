import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R16_H2_R2

/-! Uniform support bounds from the starting primes of affine prime chains. -/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R16_H2_R2_H2_R1

/- A prime chain starting at an odd prime r has fewer than r terms:
at index r-1 its affine formula is divisible by r. -/
def H1 : Prop :=
  ∀ r n : ℕ, r.Prime → 2 < r →
    (∀ i ≤ n, (2^i * (r-1) + 1).Prime) → n < r

/- Only bound the starts of the affine prime chains in a balanced support. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ (a : ℕ) (P : Finset ℕ), (Even a ∨ a.Prime) → 5 ≤ a →
    (∀ q ∈ P, q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ∉ ({23,137,547} : Finset ℕ)) →
    (2^a+1)*2^8*(∏ q ∈ P,(q+1)) = 2^(a+1)*243*(∏ q ∈ P,q) →
    ∀ r ∈ P, (r+1)/2 ∉ P → r ≤ B

lemma chain {P : Finset ℕ} (hp : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (q : ℕ) (hq : q ∈ P) :
    ∃ r ∈ P, (r+1)/2 ∉ P ∧ ∃ n : ℕ, q = 2^n*(r-1)+1 ∧
      ∀ i ≤ n, 2^i*(r-1)+1 ∈ P := by
  induction q using Nat.strong_induction_on with
  | h q ih =>
    obtain ⟨prime,ne⟩ := hp q hq
    have lower := prime.two_le
    by_cases prev : (q+1)/2 ∈ P
    · obtain ⟨k,hk⟩ := prime.odd_of_ne_two ne
      obtain ⟨r,hr,root,n,eq,terms⟩ := ih ((q+1)/2) (by omega) prev
      have next : q = 2^(n+1)*(r-1)+1 := by
        rw [pow_succ]
        calc
          q = 2 * (2^n*(r-1)) + 1 := by omega
          _ = _ := by ring
      refine ⟨r,hr,root,n+1,next,?_⟩
      intro i hi
      rcases Nat.lt_or_eq_of_le hi with lt | rfl
      · exact terms i (by omega)
      · exact next ▸ hq
    · refine ⟨q,hq,prev,0,by simp; omega,?_⟩
      intro i hi
      have : i = 0 := by omega
      simpa [this, Nat.sub_add_cancel (by omega : 1 ≤ q)] using hq

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R16_H2_R2.H2 := by
  intro length ⟨B,starts⟩
  refine ⟨2^B*B+2,?_⟩
  intro a P kind lower hp bal
  have incl : P ⊆ Finset.range (2^B*B+2) := by
    intro q hq
    obtain ⟨r,hr,root,n,eq,terms⟩ := chain (fun p h => ⟨(hp p h).1,(hp p h).2.1⟩) q hq
    have rb := starts a P kind lower hp bal r hr root
    have rn := (hp r hr).1.two_le
    have ne := (hp r hr).2.1
    have nr := length r n (hp r hr).1 (by omega) (fun i hi => (hp _ (terms i hi)).1)
    have powle : (2:ℕ)^n ≤ 2^B := Nat.pow_le_pow_right (by decide) (by omega)
    have bound := Nat.mul_le_mul powle (show r-1 ≤ B by omega)
    exact Finset.mem_range.mpr (by omega)
  simpa using Finset.card_le_card incl

end OMA.R_Erdos1052_erdos_1052_R2_H2_R16_H2_R2_H2_R1
