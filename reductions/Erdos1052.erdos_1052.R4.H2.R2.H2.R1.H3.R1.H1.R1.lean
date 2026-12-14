import OMAReductions.R_Erdos1052_erdos_1052_R4_H2_R2_H2_R1_H3_R1

namespace OMA.R_Erdos1052_erdos_1052_R4_H2_R2_H2_R1_H3_R1_H1_R1

/-- Bound the support of the least prime divisors of the odd halves. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ Q : Finset ℕ,
    (∀ q ∈ Q, ∃ p ∈ n.primeFactors, ∃ d : ℕ, 7 ≤ p ∧ Even (n.factorization p) ∧
      2 * d = 1 + p ^ n.factorization p ∧ 61 ≤ d ∧ ¬ 5 ∣ d ∧ d.minFac = q) →
      Q.card ≤ A

/-- Bound the multiplicity available at each such least prime divisor. -/
def H2 : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ p ∈ n.primeFactors,
    ∀ d : ℕ, 7 ≤ p → Even (n.factorization p) → 2 * d = 1 + p ^ n.factorization p →
    61 ≤ d → ¬ 5 ∣ d → (2 * n).factorization d.minFac ≤ C

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R4_H2_R2_H2_R1_H3_R1.H1 := by
  classical
  rintro ⟨A, hA⟩ ⟨C, hC⟩
  refine ⟨A * C, fun n hn D hD => ?_⟩
  let Q := D.image Nat.minFac
  have hs := hA n hn Q (by
    intro q hq
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨_, hl, _, h5, p, hp, h7, he, h⟩ := hD d hd
    exact ⟨p, hp, d, h7, he, h, hl, h5, rfl⟩)
  have fiber (q : ℕ) (hq : q ∈ Q) : (D.filter (fun d => d.minFac = q)).card ≤ C := by
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨_, hl, _, h5, p, hp, h7, he, h⟩ := hD b hb
    apply le_trans _ (hC n hn p hp b h7 he h hl h5)
    apply ((Nat.minFac_prime (by omega : b ≠ 1)).pow_dvd_iff_le_factorization
      (by have := hn.2; omega : 2 * n ≠ 0)).mp
    let F := D.filter (fun d => d.minFac = b.minFac)
    have witnesses : ∀ d ∈ F, ∃ r ∈ n.primeFactors, 2 * d = 1 + r ^ n.factorization r := by
      intro d hd
      obtain ⟨_, _, _, _, r, hr, _, _, hh⟩ := hD d (Finset.mem_filter.mp hd).1
      exact ⟨r, hr, hh⟩
    choose! r hr eqn using witnesses
    have inj : Set.InjOn r (F : Set ℕ) := by
      intro x hx y hy hxy
      have ex := eqn x hx
      have ey := eqn y hy
      rw [hxy] at ex
      omega
    have sub : F.image r ⊆ n.primeFactors := by
      intro t ht
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp ht
      exact hr d hd
    change b.minFac ^ F.card ∣ 2 * n
    rw [← Finset.card_image_of_injOn inj, ← Finset.prod_const,
      ← OMA.R_Erdos1052_erdos_1052_R4.balance_eq hn]
    refine (Finset.prod_dvd_prod_of_dvd _ (fun t => 1 + t ^ n.factorization t) ?_).trans
      (Finset.prod_dvd_prod_of_subset _ _ _ sub)
    intro t ht
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp ht
    rw [← eqn d hd, ← (Finset.mem_filter.mp hd).2]
    exact dvd_mul_of_dvd_right (Nat.minFac_dvd d) 2
  calc
    D.card = ∑ q ∈ Q, (D.filter (fun d => d.minFac = q)).card :=
      Finset.card_eq_sum_card_image _ _
    _ ≤ ∑ _q ∈ Q, C := Finset.sum_le_sum fiber
    _ = Q.card * C := by simp
    _ ≤ A * C := Nat.mul_le_mul_right C hs

end OMA.R_Erdos1052_erdos_1052_R4_H2_R2_H2_R1_H3_R1_H1_R1
