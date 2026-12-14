import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1

open scoped BigOperators Classical

/- Uniform arithmetic bound on the pure powers of two in the shifted support. -/
def H1 : Prop :=
  ∀ e : ℕ, 3 ≤ e →
    (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 3 → ¬ r ^ 2 ∣ 1 + 3 ^ e) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * 3 ^ e
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → Odd a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p →
      (S.filter (fun m => ∃ k : ℕ, m + 1 = 2 ^ k)).card ≤ K

/- In a balanced product with squarefree support coprime to the coefficient,
two paths from the same vertex cannot enter a vertex by different edges. -/
def H2 : Prop :=
  ∀ (c u : ℕ) (S : Finset ℕ), (∀ p ∈ S, p.Prime ∧ ¬ p ∣ c) →
    u * (∏ p ∈ S, (1 + p)) = c * ∏ p ∈ S, p →
    let edge := fun x y : ℕ => x ∈ S ∧ y ∈ S ∧ x < y ∧ x ∣ y + 1
    ∀ m p t r, Relation.ReflTransGen edge m p → Relation.ReflTransGen edge m t →
      edge p r → edge t r → p = t

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
  classical
  intro bound paths e he hs
  obtain ⟨K, hK⟩ := bound e he hs
  refine ⟨K, ?_⟩
  intro a S
  dsimp only
  intro ha ho hc hi hp hb r hr _
  let b := 2 ^ a * 3 ^ e
  have two : 2 ∣ b := dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) _
  have cop : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 * b := by
    intro p h
    obtain ⟨pr, nd⟩ := hp p h
    exact ⟨pr, fun dv => (pr.dvd_mul.mp dv).elim (fun d => nd (d.trans two)) nd⟩
  apply le_trans _ (hK a S ha ho hc hi hp hb)
  let edge := fun x y : ℕ => x ∈ S ∧ y ∈ S ∧ x < y ∧ x ∣ y + 1
  let f := fun p : ℕ => if h : ∃ m ∈ S, (∃ k : ℕ, m + 1 = 2 ^ k) ∧
      Relation.ReflTransGen edge m p then Classical.choose h else 0
  have spec (p : ℕ) (h : ∃ m ∈ S, (∃ k : ℕ, m + 1 = 2 ^ k) ∧
      Relation.ReflTransGen edge m p) :
      f p ∈ S ∧ (∃ k : ℕ, f p + 1 = 2 ^ k) ∧ Relation.ReflTransGen edge (f p) p := by
    simpa only [f, dif_pos h] using Classical.choose_spec h
  apply Finset.card_le_card_of_injOn f
  · intro p hm
    obtain ⟨_, w, _⟩ := Finset.mem_filter.mp hm
    exact Finset.mem_filter.mpr ⟨(spec p w).1, (spec p w).2.1⟩
  · intro p hp' t ht' eq
    obtain ⟨ep, wp, _⟩ := Finset.mem_filter.mp hp'
    obtain ⟨et, wt, _⟩ := Finset.mem_filter.mp ht'
    obtain ⟨ps, pl, pd⟩ := Finset.mem_filter.mp ep
    obtain ⟨ts, tl, td⟩ := Finset.mem_filter.mp et
    exact paths _ _ S cop hb (f p) p t r (spec p wp).2.2
      (eq.symm ▸ (spec t wt).2.2) ⟨ps, hr, pl, pd⟩ ⟨ts, hr, tl, td⟩

end OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
