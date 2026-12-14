import OMAReductions.R_Erdos101_erdos_101_R20_H2_R3_H3_R1_H2_R1

namespace OMA.R_Erdos101_erdos_101_R20_H2_R3_H3_R1_H2_R1_H1_R1

open EuclideanGeometry
open scoped Classical

/- An ordered simple graph of quadratic density has a cut crossed
by quadratically many edges. The ambient size n may exceed the
number of vertices, so the estimate can be iterated on subfamilies. -/
def H1 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ ε : ℝ, 0 < ε ∧ ∃ N : ℕ, ∀ n ≥ N,
    ∀ S : Finset ℝ, S.card ≤ n → ∀ E : Finset (ℝ × ℝ),
    (∀ e ∈ E, e.1 ∈ S ∧ e.2 ∈ S ∧ e.1 < e.2) →
    δ * (n : ℝ)^2 ≤ E.card → ∃ c : ℝ,
      ε * (n : ℝ)^2 ≤ (E.filter fun e => e.1 < c ∧ c < e.2).card

/- Selecting an ordered pair from each line meeting a prescribed
subset twice gives a simple graph with the same number of edges.
The inverse assignment recovers the incident line from each edge. -/
def H2 : Prop :=
  ∀ T U : Finset ℝ², U ⊆ T →
    Set.InjOn (fun p : ℝ² => p 0) (T : Set ℝ²) →
    ∀ B : Finset (AffineSubspace ℝ ℝ²),
    (∀ L ∈ B, L ∈ linesWithPointsFor 4 (T : Set ℝ²) ∧
      2 ≤ (U.filter fun p => p ∈ L).card) →
    ∃ E : Finset (ℝ × ℝ), ∃ f : ℝ × ℝ → AffineSubspace ℝ ℝ²,
      E.card = B.card ∧ Set.InjOn f (E : Set (ℝ × ℝ)) ∧
      ∀ e ∈ E, f e ∈ B ∧ e.1 < e.2 ∧
        (∃ p ∈ U, p ∈ f e ∧ p 0 = e.1) ∧
        (∃ p ∈ U, p ∈ f e ∧ p 0 = e.2)

lemma cutSide (encode : H2) {δ ε : ℝ} {N : ℕ}
    (cut : ∀ n ≥ N, ∀ S : Finset ℝ, S.card ≤ n → ∀ E : Finset (ℝ × ℝ),
      (∀ e ∈ E, e.1 ∈ S ∧ e.2 ∈ S ∧ e.1 < e.2) →
      δ * (n : ℝ)^2 ≤ E.card → ∃ c : ℝ,
        ε * (n : ℝ)^2 ≤ (E.filter fun e => e.1 < c ∧ c < e.2).card)
    (T U : Finset ℝ²) (sub : U ⊆ T) (hn : N ≤ T.card)
    (inj : Set.InjOn (fun p : ℝ² => p 0) (T : Set ℝ²))
    (B : Finset (AffineSubspace ℝ ℝ²)) (many : δ * (T.card : ℝ)^2 ≤ B.card)
    (rich : ∀ L ∈ B, L ∈ linesWithPointsFor 4 (T : Set ℝ²) ∧
      2 ≤ (U.filter fun p => p ∈ L).card) :
    ∃ c : ℝ, ∃ C : Finset (AffineSubspace ℝ ℝ²),
      ε * (T.card : ℝ)^2 ≤ C.card ∧ ∀ L ∈ C, L ∈ B ∧
      (∃ p ∈ U, p ∈ L ∧ p 0 < c) ∧ (∃ p ∈ U, p ∈ L ∧ c < p 0) := by
  classical
  obtain ⟨E, f, size, hf, edges⟩ := encode T U sub inj B rich
  obtain ⟨c, hc⟩ := cut T.card hn (U.image fun p => p 0)
    (Finset.card_image_le.trans (Finset.card_le_card sub)) E (by
      intro e he
      obtain ⟨_, lt, ⟨p, hp, _, ep⟩, q, hq, _, eq⟩ := edges e he
      exact ⟨Finset.mem_image.mpr ⟨p, hp, ep⟩, Finset.mem_image.mpr ⟨q, hq, eq⟩, lt⟩)
    (by simpa [size] using many)
  let F := E.filter fun e => e.1 < c ∧ c < e.2
  refine ⟨c, F.image f, ?_, ?_⟩
  · rwa [Finset.card_image_of_injOn (hf.mono (show (F : Set (ℝ × ℝ)) ⊆ (E : Set (ℝ × ℝ)) from
      fun _ h => (Finset.mem_filter.mp h).1))]
  · intro L hL
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hL
    obtain ⟨he, lo, hi⟩ := Finset.mem_filter.mp he
    obtain ⟨hb, _, ⟨p, hp, hpl, ep⟩, q, hq, hql, eq⟩ := edges e he
    exact ⟨hb, ⟨p, hp, hpl, ep.trans_lt lo⟩, q, hq, hql, hi.trans_eq eq.symm⟩

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R20_H2_R3_H3_R1_H2_R1.H1 := by
  classical
  intro cuts encode δ hδ
  obtain ⟨η, hη, M, left⟩ := cuts δ hδ
  obtain ⟨ε, hε, N, right⟩ := cuts η hη
  refine ⟨ε, hε, max 1 (max M N), ?_⟩
  intro T hn inj t B many rich
  obtain ⟨a, A, hA, ha⟩ := cutSide encode left T (T.filter fun p => p 0 < t)
    (Finset.filter_subset ..) (by omega) inj B many (by
      intro L hL
      exact ⟨(rich L hL).1, by simpa [Finset.filter_filter, and_comm] using (rich L hL).2.1⟩)
  obtain ⟨b, C, hC, hb⟩ := cutSide encode right T (T.filter fun p => t < p 0)
    (Finset.filter_subset ..) (by omega) inj A hA (by
      intro L hL
      have hr := rich L (ha L hL).1
      exact ⟨hr.1, by simpa [Finset.filter_filter, and_comm] using hr.2.2⟩)
  have pos : 0 < (T.card : ℝ) := by exact_mod_cast (show 0 < T.card by omega)
  obtain ⟨L, hL⟩ := Finset.card_pos.mp (show 0 < C.card by
    exact_mod_cast (lt_of_lt_of_le (mul_pos hε (pow_pos pos 2)) hC))
  obtain ⟨hLA, ⟨p, hp, _, pl⟩, _⟩ := hb L hL
  obtain ⟨_, _, q, hq, _, ql⟩ := ha L hLA
  refine ⟨a, b, ql.trans (Finset.mem_filter.mp hq).2,
    (Finset.mem_filter.mp hp).2.trans pl, C, hC, ?_⟩
  intro K hK
  obtain ⟨hKA, ⟨r, hr, hrK, rlo⟩, s, hs, hsK, shi⟩ := hb K hK
  obtain ⟨hKB, ⟨u, hu, huK, ulo⟩, v, hv, hvK, vhi⟩ := ha K hKA
  exact ⟨(rich K hKB).1, ⟨u, (Finset.mem_filter.mp hu).1, huK, ulo⟩,
    ⟨v, (Finset.mem_filter.mp hv).1, hvK, vhi, (Finset.mem_filter.mp hv).2⟩,
    ⟨r, (Finset.mem_filter.mp hr).1, hrK, (Finset.mem_filter.mp hr).2, rlo⟩,
    s, (Finset.mem_filter.mp hs).1, hsK, shi⟩

end OMA.R_Erdos101_erdos_101_R20_H2_R3_H3_R1_H2_R1_H1_R1
