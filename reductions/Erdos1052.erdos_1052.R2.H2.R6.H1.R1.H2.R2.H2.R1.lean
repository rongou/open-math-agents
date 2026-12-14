import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R6_H1_R1_H2_R2

/-! Extract disjoint pairs of primes and cancel their witnesses in the balance equation. -/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R6_H1_R1_H2_R2_H2_R1
open scoped Classical

-- An injective assignment without loops is a union of paths and cycles.
-- A maximal matching covers or meets every edge, at most three per chosen edge.
def H1 : Prop :=
  ∀ (T : Finset ℕ) (f : ℕ → ℕ), Set.InjOn f T → (∀ p ∈ T, f p ≠ p) →
    ∃ M ⊆ T, Disjoint M (M.image f) ∧ T.card ≤ 3 * M.card

-- After cancelling the distinct witnesses, each matched pair contributes
-- the numerator (1 + r) * ((1 + p) / r) and the denominator p.
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    let U := ∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)
    3 ∣ U → 1 / 100 < (∑ d ∈ c.divisors.filter (fun d => 1 < d), 1 / (d : ℚ)) →
    ∃ K : ℕ, ∀ (a : ℕ) (M V : Finset ℕ) (f : ℕ → ℕ),
      let S := (M ∪ M.image f) ∪ V
      5 ≤ a → 4 ≤ S.card → (∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * c) →
      Set.InjOn f M → Disjoint M (M.image f) → Disjoint (M ∪ M.image f) V →
      (∀ p ∈ M, p % 3 = 1 ∧ f p % 3 = 1 ∧ f p ∣ 1 + p ∧
        ∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ p + 1 → q % 3 = 1) →
      ((2 ^ a + 1) * U) * ((∏ p ∈ M, ((1 + p) / f p) * (1 + f p)) *
        ∏ v ∈ V, (1 + v)) = 2 * (2 ^ a * c) * ((∏ p ∈ M, p) * ∏ v ∈ V, v) →
      M.card ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R6_H1_R1_H2_R2.H2 := by
  classical
  intro matching bound c hc hpow U hthree hmass
  obtain ⟨K, hK⟩ := bound c hc hpow hthree hmass
  refine ⟨3 * K, ?_⟩
  intro a S ha hsize hp E
  let T := S.filter (fun p => (p % 3 = 1 ∧ ∃ r ∈ S, r % 3 = 1 ∧ r ∣ p + 1) ∧
    (∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ p + 1 → q % 3 = 1))
  have witness : ∀ p ∈ T, ∃ r ∈ S, r % 3 = 1 ∧ r ∣ p + 1 :=
    fun p h => (Finset.mem_filter.mp h).2.1.2
  let f (p : ℕ) := if h : p ∈ T then (witness p h).choose else 0
  have spec (p) (h : p ∈ T) : f p ∈ S ∧ f p % 3 = 1 ∧ f p ∣ p + 1 := by
    simpa [f, h] using (witness p h).choose_spec
  have inj : Set.InjOn f T := by
    intro p h q j he
    obtain ⟨hr, hm, hd⟩ := spec p h
    have hd' := (spec q j).2.2
    rw [← he] at hd'
    have hnd : ¬ f p ∣ c := fun d => (hp _ hr).2 (dvd_mul_of_dvd_right d _)
    have cap := OMA.R_Erdos1052_erdos_1052_R2_H2_R6_H1_R1.shift_count hc.pos.ne'
      (fun v hv => (hp v hv).1) (hp _ hr).1 (by omega : f p ≠ 2) E
    rw [Nat.factorization_eq_zero_of_not_dvd hnd, if_pos hr] at cap
    exact Finset.card_le_one.mp cap p (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h).1, hd⟩)
      q (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp j).1, hd'⟩)
  obtain ⟨M, hM, dis, cover⟩ := matching T f inj (by
    intro p h he
    have hd := (spec p h).2.2
    rw [he, Nat.dvd_add_self_left] at hd
    exact (hp p (Finset.mem_filter.mp h).1).1.not_dvd_one hd)
  let B := M ∪ M.image f
  let V := S \ B
  have sub : B ⊆ S := Finset.union_subset (hM.trans (Finset.filter_subset _ _))
    (by intro v hv; obtain ⟨p, h, rfl⟩ := Finset.mem_image.mp hv; exact (spec p (hM h)).1)
  have disV : Disjoint B V := Finset.disjoint_sdiff
  have splitS : B ∪ V = S := Finset.union_sdiff_of_subset sub
  have iM : Set.InjOn f M := inj.mono hM
  apply cover.trans (Nat.mul_le_mul_left 3 (hK a M V f ha
    (by change 4 ≤ (B ∪ V).card; rwa [splitS]) (by change ∀ p ∈ B ∪ V, _; rwa [splitS])
    iM dis disV (by
      intro p h
      have ht := Finset.mem_filter.mp (hM h)
      obtain ⟨_, hm, hd⟩ := spec p (hM h)
      exact ⟨ht.2.1.1, hm, by simpa [Nat.add_comm] using hd, ht.2.2⟩) ?_))
  have expand (g : ℕ → ℕ) : (∏ v ∈ S, g v) =
      ((∏ p ∈ M, g p) * ∏ p ∈ M, g (f p)) * ∏ v ∈ V, g v := by
    rw [← splitS, Finset.prod_union disV]
    dsimp only [B]
    rw [Finset.prod_union dis, Finset.prod_image iM]
  rw [expand (fun p => 1 + p), expand (fun p => p)] at E
  have factor : (∏ p ∈ M, (1 + p)) =
      (∏ p ∈ M, (1 + p) / f p) * ∏ p ∈ M, f p := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl (fun p h => (Nat.div_mul_cancel
      (by simpa [Nat.add_comm] using (spec p (hM h)).2.2)).symm)
  rw [factor] at E
  rw [Finset.prod_mul_distrib]
  apply Nat.eq_of_mul_eq_mul_right (Finset.prod_pos (fun p h => (hp _ (spec p (hM h)).1).1.pos) :
    0 < ∏ p ∈ M, f p)
  dsimp only [U] at E
  convert E using 1 <;> ring

end OMA.R_Erdos1052_erdos_1052_R2_H2_R6_H1_R1_H2_R2_H2_R1
