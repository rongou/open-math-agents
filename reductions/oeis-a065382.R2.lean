import OMAStatements.S_oeis_a065382

/-! A sufficient record-gap test. The first prime violating the gap
bound must set a strict record, by monotonicity of g(g-1). The largest
prime at or below a triangular number then gives the desired witness. -/
namespace OMA.R_oeis_a065382_R2

/-- Small records. A violation would have p < 11781. -/
def H1 : Prop := ∀ p q : ℕ, p.Prime → q.Prime → p < q →
    (∀ r : ℕ, p < r → r < q → ¬ r.Prime) →
    (∀ a : ℕ, a.Prime → a < p → ∃ b : ℕ, b.Prime ∧ a < b ∧ b < a + (q-p)) →
    q-p ≤ 154 → (q-p) * (q-p-1) ≤ 2*p

/-- Remaining strict record gaps. -/
def H2 : Prop := ∀ p q : ℕ, p.Prime → q.Prime → p < q →
    (∀ r : ℕ, p < r → r < q → ¬ r.Prime) →
    (∀ a : ℕ, a.Prime → a < p → ∃ b : ℕ, b.Prime ∧ a < b ∧ b < a + (q-p)) →
    154 < q-p → (q-p) * (q-p-1) ≤ 2*p

theorem gap (h₁ : H1) (h₂ : H2) (p : ℕ) (hp : p.Prime) :
    ∃ q : ℕ, q.Prime ∧ p < q ∧ (q-p) * (q-p-1) ≤ 2*p := by
  induction p using Nat.strong_induction_on with
  | h p ih =>
    have ex : ∃ q : ℕ, q.Prime ∧ p < q := by
      obtain ⟨q,hq,hq'⟩ := Nat.exists_infinite_primes (p+1)
      exact ⟨q,hq',hq⟩
    classical
    let q := Nat.find ex
    obtain ⟨hq,hl⟩ : q.Prime ∧ p < q := Nat.find_spec ex
    refine ⟨q,hq,hl,?_⟩
    have no : ∀ r : ℕ, p < r → r < q → ¬ r.Prime := by
      intro r hr hr' h
      exact Nat.find_min ex hr' ⟨h,hr⟩
    by_cases ok : (q-p) * (q-p-1) ≤ 2*p
    · exact ok
    have recd : ∀ a : ℕ, a.Prime → a < p → ∃ b : ℕ, b.Prime ∧ a < b ∧ b < a + (q-p) := by
      intro a ha ha'
      obtain ⟨b,hb,hb',bound⟩ := ih a ha' ha
      refine ⟨b,hb,hb',?_⟩
      by_contra! hh
      have hg : q-p ≤ b-a := by omega
      have := Nat.mul_le_mul hg (Nat.sub_le_sub_right hg 1)
      omega
    rcases le_or_gt (q-p) 154 with h|h
    · exact h₁ p q hp hq hl no recd h
    · exact h₂ p q hp hq hl no recd h

theorem tri (h₁ : H1) (h₂ : H2) (n : ℕ) (hn : 1 ≤ n) :
    ∃ p : ℕ, Nat.Prime p ∧ n * (n + 1) / 2 < p ∧ p ≤ (n + 1) * (n + 2) / 2 := by
  by_cases h : n = 1
  · subst n; exact ⟨2, Nat.prime_two, by decide, by decide⟩
  let t := n*(n+1)/2
  have ht : 2 ≤ t := by unfold t; have := Nat.mul_le_mul (show 2 ≤ n by omega) (show 3 ≤ n+1 by omega); omega
  let p := Nat.findGreatest Nat.Prime t
  have hp : p.Prime := Nat.findGreatest_spec ht Nat.prime_two
  have hpt : p ≤ t := Nat.findGreatest_le _
  obtain ⟨q,hq,hl,hg⟩ := gap h₁ h₂ p hp
  have hm : t < q := by
    by_contra! he
    have : q ≤ p := Nat.le_findGreatest he hq
    omega
  have hd : q-p ≤ n+1 := by
    by_contra! he
    have hh := Nat.mul_le_mul he (show n+1 ≤ q-p-1 by omega)
    unfold t at hpt
    rw [show (n+1+1)*(n+1) = n*(n+1)+2*(n+1) by ring] at hh
    omega
  refine ⟨q,hq,hm,?_⟩
  rw [show (n+1)*(n+2) = n*(n+1)+2*(n+1) by ring]
  unfold t at hpt
  omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a065382.main := tri

end OMA.R_oeis_a065382_R2
