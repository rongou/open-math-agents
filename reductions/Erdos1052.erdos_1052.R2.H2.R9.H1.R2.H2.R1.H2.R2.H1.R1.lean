import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R9_H1_R2_H2_R1_H2_R2

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R9_H1_R2_H2_R1_H2_R2_H1_R1

/-- The binary factor supplies the whole factor 65 for every odd index. -/
def H1 : Prop :=
  ∀ c b : ℕ, Odd c → Odd b →
    (∏ q ∈ (2^(6*b)*c).primeFactors, (1+q^(2^(6*b)*c).factorization q)) =
    65 * ((1+2^(6*b))/65) * ∏ q ∈ c.primeFactors, (1+q^c.factorization q)

/-- Bound the residual support after absorbing simple divisors of 65 into the core.
Both sides have had their common factor 65 removed. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    c ≠ 3^7*139^2 → ∃ K : ℕ, ∀ F : Finset ℕ, F ⊆ {5,13} →
    (∀ p ∈ F, ¬p ∣ c) → 65 ∣ c * ∏ p ∈ F, p →
    ∀ b : ℕ, Odd b → ∀ T : Finset ℕ, 4 ≤ T.card + F.card →
    (∀ p ∈ T, p.Prime ∧ ¬p ∣ 2^(6*b)*c ∧ p ≠ 5 ∧ p ≠ 13) →
    ((1+2^(6*b))/65) * (∏ q ∈ c.primeFactors, (1+q^c.factorization q)) *
      (∏ p ∈ F, (1+p)) * (∏ p ∈ T, (1+p)) =
      (2*2^(6*b)) * ((c*(∏ p ∈ F, p))/65) * ∏ p ∈ T, p → T.card ≤ K

/-- Localize divisibility by 65 away from the power of two and the residual primes. -/
def H3 : Prop :=
  ∀ a d : ℕ, ∀ T : Finset ℕ, (∀ p ∈ T, p.Prime ∧ p ≠ 5 ∧ p ≠ 13) →
    65 ∣ (2*2^a)*d*(∏ p ∈ T, p) → 65 ∣ d

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H2_R9_H1_R2_H2_R1_H2_R2.H1 := by
  intro split bound localize c hc hpow ex
  obtain ⟨K,hK⟩ := bound c hc hpow ex
  refine ⟨K+2, ?_⟩
  intro b hb
  dsimp only
  intro S hs hp eqn
  classical
  let D : Finset ℕ := {5,13}
  let F := S ∩ D
  let T := S \ D
  have hFT : Disjoint F T := by
    apply Finset.disjoint_left.mpr
    intro p hf ht
    exact (Finset.mem_sdiff.mp ht).2 (Finset.mem_inter.mp hf).2
  have union : F ∪ T = S := by ext p; simp [F,T]; tauto
  have cards := Finset.card_union_of_disjoint hFT
  rw [union] at cards
  have hF : F ⊆ D := Finset.inter_subset_right
  have hT : ∀ p ∈ T, p.Prime ∧ ¬p ∣ 2^(6*b)*c ∧ p ≠ 5 ∧ p ≠ 13 := by
    intro p h
    obtain ⟨hS,hn⟩ := Finset.mem_sdiff.mp h
    have hx := hp p hS
    simp [D] at hn
    exact ⟨hx.1,hx.2,hn⟩
  rw [split c b hc hb, ← union, Finset.prod_union hFT, Finset.prod_union hFT] at eqn
  let d := c * ∏ p ∈ F, p
  have E : 65 * (((1+2^(6*b))/65) * (∏ q ∈ c.primeFactors, (1+q^c.factorization q)) *
      (∏ p ∈ F, (1+p)) * (∏ p ∈ T, (1+p))) =
      (2*2^(6*b))*d*(∏ p ∈ T,p) := by
    dsimp [d]
    convert eqn using 1 <;> ring
  have hd := localize (6*b) d T (fun p h => ⟨(hT p h).1,(hT p h).2.2⟩)
    (E ▸ dvd_mul_right 65 _)
  have cut := hK F hF (fun p h hcdiv => (hp p (Finset.mem_inter.mp h).1).2
    (dvd_mul_of_dvd_right hcdiv _)) hd b hb T (by omega) hT
  have he := Nat.div_mul_cancel hd
  have residual : T.card ≤ K := by
    apply cut
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 65)
    rw [E]
    change _ = 65 * ((2*2^(6*b))*(d/65)*(∏ p ∈ T,p))
    conv_lhs => rw [← he]
    ring
  have small := Finset.card_le_card hF
  have two : D.card = 2 := by decide
  omega

end OMA.R_Erdos1052_erdos_1052_R2_H2_R9_H1_R2_H2_R1_H2_R2_H1_R1
