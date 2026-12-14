import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R10_H2_R1_H2_R2_H2_R2

/-! Count exceptional edges by the binary valuation of the shifted prime. -/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R10_H2_R1_H2_R2_H2_R2_H1_R1

/-- Number of distinct binary valuations in the two exceptional residue classes. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) → c ≠ 3^7*139^2 →
    ∃ L : ℕ,
    ∀ (a : ℕ) (S : Finset ℕ),
      let b := 2^a*c
      let u := ∏ p ∈ b.primeFactors, (1+p^b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬p ∣ b) →
      u*(∏ p ∈ S, (1+p)) = 2*b*(∏ p ∈ S, p) →
      let d := fun q : ℕ => ordCompl[2] (1+q)
      ∀ (q m : ℕ), (∀ i ≤ m, d^[i] q ∈ S ∧ d^[i] q % 15 = 13) →
        let v := fun i : ℕ => (1 + d^[i] q).factorization 2
        (((Finset.range m).image v).filter fun k => k % 12 = 7 ∨ k % 12 = 11).card ≤ L

/-- Uniform multiplicity of any single valuation in those classes. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) → c ≠ 3^7*139^2 →
    ∃ L : ℕ,
    ∀ (a : ℕ) (S : Finset ℕ),
      let b := 2^a*c
      let u := ∏ p ∈ b.primeFactors, (1+p^b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬p ∣ b) →
      u*(∏ p ∈ S, (1+p)) = 2*b*(∏ p ∈ S, p) →
      let d := fun q : ℕ => ordCompl[2] (1+q)
      ∀ (q m : ℕ), (∀ i ≤ m, d^[i] q ∈ S ∧ d^[i] q % 15 = 13) →
        let v := fun i : ℕ => (1 + d^[i] q).factorization 2
        ∀ k, k % 12 = 7 ∨ k % 12 = 11 →
          ((Finset.range m).filter fun i => v i = k).card ≤ L

lemma exceptional_class (x y k : ℕ) (hx : x % 15 = 13) (hy : y % 15 = 13)
    (edge : 1 + x = 2^k * y) (bad : (1+x)%7 ≠ y%7) :
    k % 12 = 7 ∨ k % 12 = 11 := by
  have period (n : ℕ) (hn : (2:ℕ)^12 % n = 1) :
      2^k % n = 2^(k%12) % n := by
    conv_lhs => rw [← Nat.div_add_mod k 12, pow_add, pow_mul, Nat.mul_mod,
      Nat.pow_mod ((2:ℕ)^12), hn, one_pow]
    simp only [Nat.mod_mul_mod, one_mul, Nat.mod_mod]
  have e := congrArg (fun t : ℕ => t % 15) edge
  change (1+x)%15 = (2^k*y)%15 at e
  rw [Nat.mul_mod, period 15 (by decide), hy] at e
  have h : (1+x)%15 = 14 := by omega
  rw [h] at e
  have b : ¬ 2^(k%12)%7 = 1 := by
    intro eq
    apply bad
    rw [edge, Nat.mul_mod, period 7 (by decide), eq, one_mul, Nat.mod_mod]
  have hr := Nat.mod_lt k (by decide : 0 < 12)
  generalize k%12 = r at *
  interval_cases r <;> norm_num at *

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R10_H2_R1_H2_R2_H2_R2.H1 := by
  classical
  intro spectrum multiplicity c hc hp he
  obtain ⟨A, hA⟩ := spectrum c hc hp he
  obtain ⟨B, hB⟩ := multiplicity c hc hp he
  refine ⟨A*B, ?_⟩
  intro a S b u ha hs hsub hprime bal d q m stay
  let v (i : ℕ) := (1 + d^[i] q).factorization 2
  let T := (((Finset.range m).image v).filter fun k => k%12 = 7 ∨ k%12 = 11)
  let E := (Finset.range m).filter fun i => (1+d^[i] q)%7 ≠ d^[i+1] q%7
  have small : T.card ≤ A := hA a S ha hs hsub hprime bal q m stay
  have maps (i : ℕ) (hi : i ∈ E) : v i ∈ T := by
    obtain ⟨hir, bad⟩ := Finset.mem_filter.mp hi
    have lt := Finset.mem_range.mp hir
    refine Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem v hir, ?_⟩
    apply exceptional_class _ _ _ (stay i (by omega)).2 (stay (i+1) lt).2 _ bad
    rw [Function.iterate_succ_apply']
    exact (Nat.ordProj_mul_ordCompl_eq_self _ 2).symm
  change E.card ≤ A*B
  calc
    E.card = _ := Finset.card_eq_sum_card_fiberwise maps
    _ ≤ ∑ _k ∈ T, B := by
      apply Finset.sum_le_sum
      intro k hk
      apply le_trans _ (hB a S ha hs hsub hprime bal q m stay k (Finset.mem_filter.mp hk).2)
      apply Finset.card_le_card
      exact Finset.filter_subset_filter _ (Finset.filter_subset _ _)
    _ ≤ A*B := by simpa using Nat.mul_le_mul_right B small

end OMA.R_Erdos1052_erdos_1052_R2_H2_R10_H2_R1_H2_R2_H2_R2_H1_R1
