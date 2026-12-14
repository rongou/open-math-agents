import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H1_R2_H2_R1_H1_R1_H1_R1

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1

open scoped BigOperators Classical

/- Squarefree support gives disjoint predecessor trees below siblings. -/
def H1 : Prop :=
  ∀ (b u : ℕ) (S : Finset ℕ), (∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2*b) →
    u * (∏ p ∈ S, (1+p)) = (2*b) * ∏ p ∈ S, p →
    ∀ r ∈ S, ∀ p ∈ (S.filter (fun p => p < r ∧ p ∣ r + 1)), ∀ t ∈ (S.filter (fun p => p < r ∧ p ∣ r + 1)),
      ∀ q ∈ S, Relation.ReflTransGen (fun x y : ℕ => x ∈ S ∧ y ∈ S ∧ x < y ∧ x ∣ y + 1) q p →
        Relation.ReflTransGen (fun x y : ℕ => x ∈ S ∧ y ∈ S ∧ x < y ∧ x ∣ y + 1) q t → p = t

/- Count only predecessors whose entire subtree avoids successors divisible by three. -/
def H2 : Prop :=
  ∀ e : ℕ, 3 ≤ e →
    (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 3 → ¬ r ^ 2 ∣ 1 + 3 ^ e) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * 3 ^ e
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → Odd a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p →
      ∀ r ∈ S, 3 ∣ r + 1 →
        ((S.filter (fun p => p < r ∧ p ∣ r + 1)).filter (fun p => (∃ m ∈ S, (∃ k : ℕ, m + 1 = 2 ^ k) ∧ Relation.ReflTransGen (fun x y : ℕ => x ∈ S ∧ y ∈ S ∧ x < y ∧ x ∣ y + 1) m p) ∧
          ∀ q ∈ S, Relation.ReflTransGen (fun x y : ℕ => x ∈ S ∧ y ∈ S ∧ x < y ∧ x ∣ y + 1) q p → ¬ 3 ∣ q + 1)).card ≤ K

/- Each successor divisible by three consumes one copy of three in the balance. -/
def H3 : Prop :=
  ∀ (a e u : ℕ) (S : Finset ℕ), (∀ p ∈ S, p.Prime ∧ p ≠ 3) →
    u * (∏ p ∈ S, (1+p)) = (2*(2^a*3^e)) * ∏ p ∈ S, p →
    (S.filter (fun q => 3 ∣ q + 1)).card ≤ e

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H1_R2_H2_R1_H1_R1_H1_R1.H2 := by
  classical
  intro disjoint clean budget e he hs
  obtain ⟨K, hK⟩ := clean e he hs
  refine ⟨K + e, ?_⟩
  intro a S
  dsimp only
  intro ha ho hc hi hp hb r hr hd T f hT _ hf
  let bad := fun p => ∃ q ∈ S, Relation.ReflTransGen (fun x y : ℕ => x ∈ S ∧ y ∈ S ∧ x < y ∧ x ∣ y + 1) q p ∧ 3 ∣ q + 1
  let B := T.filter bad
  let A := T.filter (fun p => ¬ bad p)
  have haK : A.card ≤ K := by
    apply le_trans (Finset.card_le_card _) (hK a S ha ho hc hi hp hb r hr hd)
    intro p hm
    obtain ⟨ht, hn⟩ := Finset.mem_filter.mp hm
    obtain ⟨hmS, hmK, hpath⟩ := hf p ht
    exact Finset.mem_filter.mpr ⟨hT ht, ⟨f p, hmS, hmK, hpath⟩,
      fun q hq path dv => hn ⟨q, hq, path, dv⟩⟩
  have witnesses : ∀ p ∈ B, ∃ q ∈ S, Relation.ReflTransGen (fun x y : ℕ => x ∈ S ∧ y ∈ S ∧ x < y ∧ x ∣ y + 1) q p ∧ 3 ∣ q + 1 :=
    fun _ hm => (Finset.mem_filter.mp hm).2
  choose g hg using witnesses
  have htwo : 2 ∣ 2^a * 3^e := dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) _
  have hthree : 3 ∣ 2^a * 3^e := dvd_mul_of_dvd_right (dvd_pow_self 3 (by omega)) _
  have hcop : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2*(2^a*3^e) := by
    intro p hm
    obtain ⟨pr, hn⟩ := hp p hm
    refine ⟨pr, fun dv => ?_⟩
    rcases pr.dvd_mul.mp dv with h | h
    · exact hn (h.trans htwo)
    · exact hn h
  have hBe : B.card ≤ e := by
    apply le_trans _ (budget a e _ S (fun p hm => ⟨(hp p hm).1, fun eq => (hp p hm).2 (eq ▸ hthree)⟩) hb)
    apply Finset.card_le_card_of_injOn (fun p => if h : p ∈ B then g p h else 0)
    · intro p hm
      change p ∈ B at hm
      change (if h : p ∈ B then g p h else 0) ∈ S.filter (fun q => 3 ∣ q + 1)
      simp only [dif_pos hm]
      exact Finset.mem_filter.mpr ⟨(hg p hm).1, (hg p hm).2.2⟩
    · intro p hpB t htB eq
      change p ∈ B at hpB
      change t ∈ B at htB
      simp only [dif_pos hpB, dif_pos htB] at eq
      apply disjoint _ _ S hcop hb r hr p (hT (Finset.mem_filter.mp hpB).1)
        t (hT (Finset.mem_filter.mp htB).1) (g p hpB) (hg p hpB).1 (hg p hpB).2.1
      rw [eq]
      exact (hg t htB).2.1
  have hsum : B.card + A.card = T.card := Finset.card_filter_add_card_filter_not ..
  omega

end OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1
