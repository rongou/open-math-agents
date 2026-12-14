import OMAReductions.R_Erdos101_erdos_101_R12_H2_R2_H2_R1

/-! Repeatedly cut the three adjacent pairs of an oriented segment. -/

namespace OMA.R_Erdos101_erdos_101_R12_H2_R2_H2_R1_H1_R1

open EuclideanGeometry
open scoped Classical Finset

/-- A dense family with distinct ordered endpoint pairs admits a common cut.
Partition the ordered vertices into consecutive blocks of size at most c n / 2.
Within-block pairs cost at most c n² / 2. Pigeonhole the right boundaries
of the source blocks of the remaining pairs. -/
def H1 : Prop :=
  ∀ c : ℝ, 0 < c → ∃ d : ℝ, 0 < d ∧ ∃ M : ℕ,
    ∀ (α β : Type) (V : Finset α) (T : Finset β) (x : α → ℝ) (a b : β → α),
      M ≤ V.card → Set.InjOn x (V : Set α) → c * (V.card : ℝ)^2 ≤ T.card →
      (∀ q ∈ T, a q ∈ V ∧ b q ∈ V ∧ x (a q) < x (b q)) →
      Set.InjOn (fun q => (a q, b q)) (T : Set β) →
      ∃ u : ℝ, ∃ R ⊆ T, d * (V.card : ℝ)^2 ≤ R.card ∧
        ∀ q ∈ R, x (a q) < u ∧ u < x (b q)

/-- A generic projection separates the vertices. One of its two orientations
orders at least half the segments from their first endpoint to their last. -/
def H2 : Prop :=
  ∀ (A B : Finset ℝ²) (Q : Finset (ℝ² × ℝ² × ℝ² × ℝ²)),
      (∀ q ∈ Q, q.1 ∈ A ∧ q.2.2.2 ∈ A ∧ q.2.1 ∈ B ∧ q.2.2.1 ∈ B ∧
        q.1 ≠ q.2.2.2 ∧ ∃ s t : ℝ, 0 < s ∧ s < t ∧ t < 1 ∧
          q.2.1 = (1-s) • q.1 + s • q.2.2.2 ∧
          q.2.2.1 = (1-t) • q.1 + t • q.2.2.2) →
      ∃ (f : ℝ² →ₗ[ℝ] ℝ) (T : Finset (ℝ² × ℝ² × ℝ² × ℝ²)),
        Set.InjOn f ((A ∪ B : Finset ℝ²) : Set ℝ²) ∧ T ⊆ Q ∧
        (Q.card : ℝ) / 2 ≤ T.card ∧ ∀ q ∈ T,
          f q.1 < f q.2.1 ∧ f q.2.1 < f q.2.2.1 ∧ f q.2.2.1 < f q.2.2.2

private lemma pair_unique {S T : Finset ℝ²} {a b : ℝ²} (hne : a ≠ b)
    (ha : a ∈ S ∩ T) (hb : b ∈ S ∩ T) : 2 ≤ (S ∩ T).card := by
  have h : ({a,b} : Finset ℝ²) ⊆ S ∩ T := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact ha
    · exact hb
  simpa [Finset.card_pair hne] using Finset.card_le_card h

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R12_H2_R2_H2_R1.H1 := by
  intro cut orient ε hε
  obtain ⟨d, hd, M, first⟩ := cut (ε / 2) (by positivity)
  obtain ⟨e, he, N, second⟩ := cut d hd
  obtain ⟨δ, hδ, K, third⟩ := cut e he
  refine ⟨δ, hδ, max M (max N K), ?_⟩
  intro A B Q hn disj dense geom pack
  obtain ⟨f,T,inj,sub,half,ord⟩ := orient A B Q geom
  rw [← Finset.card_union_of_disjoint disj] at hn dense ⊢
  have size : ε / 2 * ((A ∪ B).card : ℝ)^2 ≤ T.card := by linarith
  let τ := ℝ² × ℝ² × ℝ² × ℝ²
  obtain ⟨u,U,su,ds,sep0⟩ := first ℝ² τ (A ∪ B) T f
    (fun q => q.1) (fun q => q.2.1) (by omega) inj size (by
      intro q h
      have g := geom q (sub h)
      have o := ord q h
      exact ⟨Finset.mem_union_left _ g.1, Finset.mem_union_right _ g.2.2.1, o.1⟩) (by
      intro q h r k eq
      obtain ⟨ea, eb⟩ := Prod.mk.inj eq
      apply pack q (sub h) r (sub k)
      apply pair_unique (a := q.1) (b := q.2.1)
      · exact fun z => (ord q h).1.ne (congrArg f z)
      · apply Finset.mem_inter.mpr
        exact ⟨by simp, by rw [ea]; simp⟩
      · apply Finset.mem_inter.mpr
        exact ⟨by simp, by rw [eb]; simp⟩)
  obtain ⟨v,W,sw,es,sep1⟩ := second ℝ² τ (A ∪ B) U f
    (fun q => q.2.1) (fun q => q.2.2.1) (by omega) inj ds (by
      intro q h
      have g := geom q (sub (su h))
      have o := ord q (su h)
      exact ⟨Finset.mem_union_right _ g.2.2.1, Finset.mem_union_right _ g.2.2.2.1, o.2.1⟩) (by
      intro q h r k eq
      obtain ⟨ea, eb⟩ := Prod.mk.inj eq
      apply pack q (sub (su h)) r (sub (su k))
      apply pair_unique (a := q.2.1) (b := q.2.2.1)
      · exact fun z => (ord q (su h)).2.1.ne (congrArg f z)
      · apply Finset.mem_inter.mpr
        exact ⟨by simp, by rw [ea]; simp⟩
      · apply Finset.mem_inter.mpr
        exact ⟨by simp, by rw [eb]; simp⟩)
  obtain ⟨w,R,sr,fs,sep2⟩ := third ℝ² τ (A ∪ B) W f
    (fun q => q.2.2.1) (fun q => q.2.2.2) (by omega) inj es (by
      intro q h
      have g := geom q (sub (su (sw h)))
      have o := ord q (su (sw h))
      exact ⟨Finset.mem_union_right _ g.2.2.2.1, Finset.mem_union_left _ g.2.1, o.2.2⟩) (by
      intro q h r k eq
      obtain ⟨ea, eb⟩ := Prod.mk.inj eq
      apply pack q (sub (su (sw h))) r (sub (su (sw k)))
      apply pair_unique (a := q.2.2.1) (b := q.2.2.2)
      · exact fun z => (ord q (su (sw h))).2.2.ne (congrArg f z)
      · apply Finset.mem_inter.mpr
        exact ⟨by simp, by rw [ea]; simp⟩
      · apply Finset.mem_inter.mpr
        exact ⟨by simp, by rw [eb]; simp⟩)
  refine ⟨f,u,v,w,R,sr.trans (sw.trans (su.trans sub)),fs,?_⟩
  intro q h
  obtain ⟨a,b⟩ := sep0 q (sw (sr h))
  obtain ⟨c,d'⟩ := sep1 q (sr h)
  exact ⟨a,b,c,d',sep2 q h⟩

end OMA.R_Erdos101_erdos_101_R12_H2_R2_H2_R1_H1_R1
