import OMAReductions.R_arxiv_2503_08406_R2

/-!
# Proof of H1 (Erdős–Lovász 1975, k = 3): intersecting 3-graphs with τ ≥ 3 have at most 10 edges

Credit: @bigdegenenergy

We prove `OMA.R_arxiv_2503_08406_R2.H1`: every intersecting 3-uniform hypergraph on `Fin n`
whose covering number is at least 3 (every set of at most 2 vertices is avoided by some edge)
has at most 10 edges.

Proof outline:
1. By 2-resilience, every pair of distinct vertices has codegree at most 3.
2. If some pair `{u, v}` has codegree 3, there is a unique edge `A` avoiding `{u, v}`, and
   the remaining edges split into two cross-intersecting families of 2-element sets hitting `A`,
   neither covered by any single vertex of `A`. Analyzing whether either family is a star,
   a triangle, or both contain two disjoint edges yields at most 6 remaining edges, so at most
   `3 + 1 + 6 = 10` edges in total.
3. Otherwise, the maximum codegree is at most 2, so the maximum vertex degree is at most 6:
   - Degree 6 is impossible by double-counting incidences between the 6-edge link graph `G`
     and edges avoiding `v`.
   - If some vertex has degree 5, its 5-edge link graph `G` has maximum degree at most 2, and
     we prove directly that any 5-edge graph with maximum degree at most 2 has at most 5
     3-vertex covers (branching on a degree-2 vertex reduces to bounding 2-vertex covers of
     a 3-edge graph with maximum degree at most 2 by 3), giving at most `5 + 5 = 10` edges.
   - If every vertex has degree at most 4, fixing any edge `e` shows at most `1 + 3 * 3 = 10`
     edges intersect `e`.
-/

namespace OMA.P_arxiv_2503_08406_R2_H1

private lemma card_filter_add_card_filter_not {α : Type*} (s : Finset α) (p : α → Prop)
    [DecidablePred p] :
    (s.filter p).card + (s.filter (fun x => ¬ p x)).card = s.card := by
  simp only [Finset.card_filter, ← Finset.sum_add_distrib]
  have h : ∀ x ∈ s, (if p x then 1 else 0) + (if ¬ p x then 1 else 0) = 1 := by
    intro x _; by_cases hx : p x <;> simp [hx]
  rw [Finset.sum_congr rfl h]
  simp

private lemma exists_other_of_card_two {α : Type*} [DecidableEq α] {p : Finset α} {a : α}
    (hcard : p.card = 2) (ha : a ∈ p) : ∃ b, b ≠ a ∧ p = {a, b} := by
  have h1 : (p.erase a).card = 1 := by
    rw [Finset.card_erase_of_mem ha, hcard]
  obtain ⟨b, hb⟩ := Finset.card_eq_one.mp h1
  have hba : b ≠ a := by
    intro h
    have hmem : b ∈ p.erase a := by rw [hb]; exact Finset.mem_singleton_self b
    exact (Finset.mem_erase.mp hmem).1 h
  refine ⟨b, hba, ?_⟩
  rw [← Finset.insert_erase ha, hb]

private lemma eq_pair_of_card_two {α : Type*} [DecidableEq α] {p : Finset α} {a b : α}
    (hcard : p.card = 2) (ha : a ∈ p) (hb : b ∈ p) (hab : a ≠ b) : p = {a, b} := by
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  · rw [Finset.card_pair hab, hcard]

private lemma eq_triple_of_card_three {α : Type*} [DecidableEq α] {e : Finset α} {a b c : α}
    (hcard : e.card = 3) (ha : a ∈ e) (hb : b ∈ e) (hc : c ∈ e)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : e = {a, b, c} := by
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  · have h3 : ({a, b, c} : Finset α).card = 3 := by
      have ha_not : a ∉ ({b, c} : Finset α) := by simp [hab, hac]
      rw [Finset.card_insert_of_notMem ha_not, Finset.card_pair hbc]
    rw [h3, hcard]

private lemma card_image_erase_eq {α : Type*} [DecidableEq α]
    (S : Finset (Finset α)) (v : α) (hv : ∀ f ∈ S, v ∈ f) :
    (S.image (fun f => f.erase v)).card = S.card := by
  apply Finset.card_image_of_injOn
  intro f hf g hg hfg
  have h1 := Finset.insert_erase (hv f hf)
  have h2 := Finset.insert_erase (hv g hg)
  dsimp only at hfg
  rw [← h1, ← h2, hfg]

private lemma sum_filter_card_eq_sum_inter_card {α : Type*} [DecidableEq α]
    (G : Finset (Finset α)) (e : Finset α) :
    ∑ x ∈ e, (G.filter (fun p => x ∈ p)).card = ∑ p ∈ G, (e ∩ p).card := by
  have hL : ∀ x ∈ e, (G.filter (fun p => x ∈ p)).card = ∑ p ∈ G, if x ∈ p then 1 else 0 := by
    intro x _
    exact Finset.card_filter (fun p => x ∈ p) G
  have hR : ∀ p ∈ G, (e ∩ p).card = ∑ x ∈ e, if x ∈ p then 1 else 0 := by
    intro p _
    have hEq : e ∩ p = e.filter (fun x => x ∈ p) := by
      ext x
      simp [Finset.mem_inter, Finset.mem_filter]
    rw [hEq, Finset.card_filter]
  rw [Finset.sum_congr rfl hL, Finset.sum_comm]
  exact Finset.sum_congr rfl (fun p hp => (hR p hp).symm)

private lemma card_le_sum_deg_of_cover {α : Type*} [DecidableEq α]
    (G : Finset (Finset α)) (e : Finset α)
    (hcov : ∀ p ∈ G, ¬ Disjoint e p) :
    G.card ≤ ∑ x ∈ e, (G.filter (fun p => x ∈ p)).card := by
  rw [sum_filter_card_eq_sum_inter_card]
  calc
    G.card = ∑ _p ∈ G, 1 := by simp
    _ ≤ ∑ p ∈ G, (e ∩ p).card := by
      apply Finset.sum_le_sum
      intro p hp
      obtain ⟨x, hxe, hxp⟩ := Finset.not_disjoint_iff.mp (hcov p hp)
      exact Finset.card_pos.mpr ⟨x, Finset.mem_inter.mpr ⟨hxe, hxp⟩⟩

private lemma codeg_le_three {n : ℕ} (edges : Finset (Finset (Fin n)))
    (h3 : ∀ e ∈ edges, e.card = 3)
    (hinter : ∀ e ∈ edges, ∀ f ∈ edges, ¬ Disjoint e f)
    (havoid : ∀ deleted : Finset (Fin n), deleted.card ≤ 2 → ∃ e ∈ edges, Disjoint e deleted)
    (u v : Fin n) (huv : u ≠ v) :
    (edges.filter (fun f => u ∈ f ∧ v ∈ f)).card ≤ 3 := by
  have hdel : ({u, v} : Finset (Fin n)).card ≤ 2 := by
    rw [Finset.card_pair huv]
  obtain ⟨e, he, hdisj⟩ := havoid {u, v} hdel
  have hu_e : u ∉ e := fun h => Finset.disjoint_left.mp hdisj h (by simp)
  have hv_e : v ∉ e := fun h => Finset.disjoint_left.mp hdisj h (by simp)
  have hsub : edges.filter (fun f => u ∈ f ∧ v ∈ f) ⊆ e.image (fun w => {u, v, w}) := by
    intro f hf
    simp only [Finset.mem_filter] at hf
    obtain ⟨hf_ed, hu_f, hv_f⟩ := hf
    obtain ⟨w, hwf, hwe⟩ := Finset.not_disjoint_iff.mp (hinter f hf_ed e he)
    have hwu : w ≠ u := fun h => hu_e (h ▸ hwe)
    have hwv : w ≠ v := fun h => hv_e (h ▸ hwe)
    have hfeq : f = {u, v, w} :=
      eq_triple_of_card_three (h3 f hf_ed) hu_f hv_f hwf huv hwu.symm hwv.symm
    exact Finset.mem_image.mpr ⟨w, hwe, hfeq.symm⟩
  calc
    (edges.filter (fun f => u ∈ f ∧ v ∈ f)).card
        ≤ (e.image (fun w => {u, v, w})).card := Finset.card_le_card hsub
    _ ≤ e.card := Finset.card_image_le
    _ = 3 := h3 e he

/-! ### Codegree 3 case: cross-intersecting pair families -/

private lemma star_bound {n : ℕ} (A : Finset (Fin n)) (hA : A.card = 3)
    (P Q : Finset (Finset (Fin n)))
    (hP : ∀ p ∈ P, p.card = 2 ∧ ¬ Disjoint p A)
    (hQ : ∀ q ∈ Q, q.card = 2 ∧ ¬ Disjoint q A)
    (hPQ : ∀ p ∈ P, ∀ q ∈ Q, ¬ Disjoint p q)
    (hP_noA : ∀ a ∈ A, ∃ p ∈ P, a ∉ p)
    (x : Fin n) (hx : ∀ p ∈ P, x ∈ p) :
    P.card + Q.card ≤ 6 := by
  have hxA : x ∉ A := by
    intro hx_in
    obtain ⟨p, hpP, hxp⟩ := hP_noA x hx_in
    exact hxp (hx p hpP)
  set S : Finset (Fin n) := A.filter (fun a => ({x, a} : Finset (Fin n)) ∈ P)
  have hP_eq : P = S.image (fun a => {x, a}) := by
    ext p
    simp only [Finset.mem_image, S, Finset.mem_filter]
    constructor
    · intro hpP
      obtain ⟨hp2, hpA⟩ := hP p hpP
      obtain ⟨a, hap, haA⟩ := Finset.not_disjoint_iff.mp hpA
      have hxa : x ≠ a := fun h => hxA (h ▸ haA)
      have hpeq : p = {x, a} := eq_pair_of_card_two hp2 (hx p hpP) hap hxa
      exact ⟨a, ⟨haA, hpeq ▸ hpP⟩, hpeq.symm⟩
    · rintro ⟨a, ⟨_, hmem⟩, rfl⟩
      exact hmem
  have hS_inj : Set.InjOn (fun a : Fin n => ({x, a} : Finset (Fin n))) S := by
    intro a ha b hb hab
    have haA : a ∈ A := (Finset.mem_filter.mp ha).1
    have hxa : a ≠ x := fun h => hxA (h ▸ haA)
    dsimp only at hab
    have ha_in : a ∈ ({x, b} : Finset (Fin n)) := by
      rw [← hab]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha_in
    rcases ha_in with rfl | rfl
    · exact absurd rfl hxa
    · rfl
  have hP_card : P.card = S.card := by
    rw [hP_eq, Finset.card_image_of_injOn hS_inj]
  have hS_le : S.card ≤ 3 := by
    calc
      S.card ≤ A.card := Finset.card_le_card (Finset.filter_subset _ _)
      _ = 3 := hA
  have hS_ge2 : 2 ≤ S.card := by
    by_contra hlt
    have hcases : S.card = 0 ∨ S.card = 1 := by omega
    rcases hcases with h0 | h1
    · have hSemp : S = ∅ := Finset.card_eq_zero.mp h0
      have hPemp : P = ∅ := by rw [hP_eq, hSemp]; simp
      obtain ⟨a, haA⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
      obtain ⟨p, hpP, _⟩ := hP_noA a haA
      rw [hPemp] at hpP
      simp at hpP
    · obtain ⟨a, hSa⟩ := Finset.card_eq_one.mp h1
      have haS : a ∈ S := by rw [hSa]; exact Finset.mem_singleton_self a
      have haA : a ∈ A := (Finset.mem_filter.mp haS).1
      obtain ⟨p, hpP, hap⟩ := hP_noA a haA
      rw [hP_eq, hSa] at hpP
      simp only [Finset.image_singleton, Finset.mem_singleton] at hpP
      rw [hpP] at hap
      exact hap (by simp)
  have hS_cases : S.card = 2 ∨ S.card = 3 := by omega
  rcases hS_cases with hS2 | hS3
  · obtain ⟨a₁, a₂, ha12, hS_eq⟩ := Finset.card_eq_two.mp hS2
    have hp1 : ({x, a₁} : Finset (Fin n)) ∈ P := by
      have : a₁ ∈ S := by rw [hS_eq]; simp
      exact (Finset.mem_filter.mp this).2
    have hp2 : ({x, a₂} : Finset (Fin n)) ∈ P := by
      have : a₂ ∈ S := by rw [hS_eq]; simp
      exact (Finset.mem_filter.mp this).2
    have hQ_sub : Q ⊆ insert ({a₁, a₂} : Finset (Fin n)) (A.image (fun a => {x, a})) := by
      intro q hqQ
      obtain ⟨hq2, hqA⟩ := hQ q hqQ
      by_cases hxq : x ∈ q
      · apply Finset.mem_insert_of_mem
        obtain ⟨a, haq, haA⟩ := Finset.not_disjoint_iff.mp hqA
        have hxa : x ≠ a := fun h => hxA (h ▸ haA)
        exact Finset.mem_image.mpr ⟨a, haA, (eq_pair_of_card_two hq2 hxq haq hxa).symm⟩
      · apply Finset.mem_insert.mpr
        left
        obtain ⟨w1, hw1p, hw1q⟩ := Finset.not_disjoint_iff.mp (hPQ _ hp1 q hqQ)
        obtain ⟨w2, hw2p, hw2q⟩ := Finset.not_disjoint_iff.mp (hPQ _ hp2 q hqQ)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw1p hw2p
        have ha1q : a₁ ∈ q := by
          rcases hw1p with rfl | rfl
          · exact absurd hw1q hxq
          · exact hw1q
        have ha2q : a₂ ∈ q := by
          rcases hw2p with rfl | rfl
          · exact absurd hw2q hxq
          · exact hw2q
        exact eq_pair_of_card_two hq2 ha1q ha2q ha12
    have hQ_card : Q.card ≤ 4 := by
      calc
        Q.card ≤ (insert ({a₁, a₂} : Finset (Fin n)) (A.image (fun a => ({x, a} : Finset (Fin n))))).card :=
          Finset.card_le_card hQ_sub
        _ ≤ (A.image (fun a => ({x, a} : Finset (Fin n)))).card + 1 := Finset.card_insert_le _ _
        _ ≤ A.card + 1 := Nat.add_le_add_right Finset.card_image_le 1
        _ = 4 := by rw [hA]
    omega
  · have hSA : S = A := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by omega)
    have hQ_sub : Q ⊆ A.image (fun a => {x, a}) := by
      intro q hqQ
      obtain ⟨hq2, hqA⟩ := hQ q hqQ
      have hxq : x ∈ q := by
        by_contra hxq
        have hAq : A ⊆ q := by
          intro a haA
          have hmemP : ({x, a} : Finset (Fin n)) ∈ P := by
            rw [← hSA] at haA
            exact (Finset.mem_filter.mp haA).2
          obtain ⟨w, hwp, hwq⟩ := Finset.not_disjoint_iff.mp (hPQ _ hmemP q hqQ)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hwp
          rcases hwp with rfl | rfl
          · exact absurd hwq hxq
          · exact hwq
        have hle := Finset.card_le_card hAq
        omega
      obtain ⟨a, haq, haA⟩ := Finset.not_disjoint_iff.mp hqA
      have hxa : x ≠ a := fun h => hxA (h ▸ haA)
      exact Finset.mem_image.mpr ⟨a, haA, (eq_pair_of_card_two hq2 hxq haq hxa).symm⟩
    have hQ_card : Q.card ≤ 3 := by
      calc
        Q.card ≤ (A.image (fun a => {x, a})).card := Finset.card_le_card hQ_sub
        _ ≤ A.card := Finset.card_image_le
        _ = 3 := hA
    omega

private lemma triangle_bound {n : ℕ}
    (P Q : Finset (Finset (Fin n)))
    (hP2 : ∀ p ∈ P, p.card = 2)
    (hQ2 : ∀ q ∈ Q, q.card = 2)
    (hPQ : ∀ p ∈ P, ∀ q ∈ Q, ¬ Disjoint p q)
    (hPne : P.Nonempty)
    (hPint : ∀ p₁ ∈ P, ∀ p₂ ∈ P, ¬ Disjoint p₁ p₂)
    (hP_not_star : ¬ ∃ x : Fin n, ∀ p ∈ P, x ∈ p) :
    P.card + Q.card ≤ 6 := by
  obtain ⟨p₁, hp₁P⟩ := hPne
  obtain ⟨x, y, hxy, hp₁_eq⟩ := Finset.card_eq_two.mp (hP2 p₁ hp₁P)
  have hx_not : ¬ ∀ p ∈ P, x ∈ p := fun h => hP_not_star ⟨x, h⟩
  push Not at hx_not
  obtain ⟨p₂, hp₂P, hx_not_p₂⟩ := hx_not
  obtain ⟨w, hwp₁, hwp₂⟩ := Finset.not_disjoint_iff.mp (hPint p₁ hp₁P p₂ hp₂P)
  rw [hp₁_eq] at hwp₁
  simp only [Finset.mem_insert, Finset.mem_singleton] at hwp₁
  have hy_p₂ : y ∈ p₂ := by
    rcases hwp₁ with rfl | rfl
    · exact absurd hwp₂ hx_not_p₂
    · exact hwp₂
  obtain ⟨z, hzy, hp₂_eq⟩ := exists_other_of_card_two (hP2 p₂ hp₂P) hy_p₂
  have hzx : z ≠ x := fun h => hx_not_p₂ (by rw [hp₂_eq, ← h]; simp)
  have hy_not : ¬ ∀ p ∈ P, y ∈ p := fun h => hP_not_star ⟨y, h⟩
  push Not at hy_not
  obtain ⟨p₃, hp₃P, hy_not_p₃⟩ := hy_not
  have hx_p₃ : x ∈ p₃ := by
    obtain ⟨u, hup₁, hup₃⟩ := Finset.not_disjoint_iff.mp (hPint p₁ hp₁P p₃ hp₃P)
    rw [hp₁_eq] at hup₁
    simp only [Finset.mem_insert, Finset.mem_singleton] at hup₁
    rcases hup₁ with rfl | rfl
    · exact hup₃
    · exact absurd hup₃ hy_not_p₃
  have hz_p₃ : z ∈ p₃ := by
    obtain ⟨u, hup₂, hup₃⟩ := Finset.not_disjoint_iff.mp (hPint p₂ hp₂P p₃ hp₃P)
    rw [hp₂_eq] at hup₂
    simp only [Finset.mem_insert, Finset.mem_singleton] at hup₂
    rcases hup₂ with rfl | rfl
    · exact absurd hup₃ hy_not_p₃
    · exact hup₃
  have hp₃_eq : p₃ = {x, z} := eq_pair_of_card_two (hP2 p₃ hp₃P) hx_p₃ hz_p₃ hzx.symm
  let T : Finset (Finset (Fin n)) := {{x, y}, {y, z}, {x, z}}
  have hT_card : T.card ≤ 3 := by
    calc
      T.card ≤ ({({y, z} : Finset (Fin n)), {x, z}} : Finset _).card + 1 := Finset.card_insert_le _ _
      _ ≤ ({({x, z} : Finset (Fin n))} : Finset _).card + 1 + 1 :=
        Nat.add_le_add_right (Finset.card_insert_le _ _) 1
      _ = 3 := by simp
  have hmemT : ∀ r : Finset (Fin n), r.card = 2 →
      ¬ Disjoint p₁ r → ¬ Disjoint p₂ r → ¬ Disjoint p₃ r → r ∈ T := by
    intro r hr2 h1 h2 h3
    rw [hp₁_eq] at h1
    rw [hp₂_eq] at h2
    rw [hp₃_eq] at h3
    by_cases hxr : x ∈ r
    · by_cases hyr : y ∈ r
      · have hreq : r = {x, y} := eq_pair_of_card_two hr2 hxr hyr hxy
        rw [hreq]; simp [T]
      · obtain ⟨u, hup, hur⟩ := Finset.not_disjoint_iff.mp h2
        simp only [Finset.mem_insert, Finset.mem_singleton] at hup
        have hzr : z ∈ r := by
          rcases hup with rfl | rfl
          · exact absurd hur hyr
          · exact hur
        have hreq : r = {x, z} := eq_pair_of_card_two hr2 hxr hzr hzx.symm
        rw [hreq]; simp [T]
    · obtain ⟨u, hup, hur⟩ := Finset.not_disjoint_iff.mp h1
      simp only [Finset.mem_insert, Finset.mem_singleton] at hup
      have hyr : y ∈ r := by
        rcases hup with rfl | rfl
        · exact absurd hur hxr
        · exact hur
      obtain ⟨v, hvp, hvr⟩ := Finset.not_disjoint_iff.mp h3
      simp only [Finset.mem_insert, Finset.mem_singleton] at hvp
      have hzr : z ∈ r := by
        rcases hvp with rfl | rfl
        · exact absurd hvr hxr
        · exact hvr
      have hreq : r = {y, z} := eq_pair_of_card_two hr2 hyr hzr hzy.symm
      rw [hreq]; simp [T]
  have hP_sub : P ⊆ T := fun p hp =>
    hmemT p (hP2 p hp) (hPint p₁ hp₁P p hp) (hPint p₂ hp₂P p hp) (hPint p₃ hp₃P p hp)
  have hQ_sub : Q ⊆ T := fun q hq =>
    hmemT q (hQ2 q hq) (hPQ p₁ hp₁P q hq) (hPQ p₂ hp₂P q hq) (hPQ p₃ hp₃P q hq)
  have hP_le : P.card ≤ 3 := le_trans (Finset.card_le_card hP_sub) hT_card
  have hQ_le : Q.card ≤ 3 := le_trans (Finset.card_le_card hQ_sub) hT_card
  omega

private lemma pair_hitting_two_disjoint {α : Type*} [DecidableEq α]
    {a b c d : α} {r : Finset α}
    (hr : r.card = 2)
    (h1 : ¬ Disjoint ({a, b} : Finset α) r)
    (h2 : ¬ Disjoint ({c, d} : Finset α) r)
    (hdisj : Disjoint ({a, b} : Finset α) ({c, d} : Finset α)) :
    r ∈ ({({a, c} : Finset α), {a, d}, {b, c}, {b, d}} : Finset (Finset α)) := by
  obtain ⟨u, hu1, hur⟩ := Finset.not_disjoint_iff.mp h1
  obtain ⟨v, hv2, hvr⟩ := Finset.not_disjoint_iff.mp h2
  have huv : u ≠ v := fun h => Finset.disjoint_left.mp hdisj hu1 (h ▸ hv2)
  have hreq : r = {u, v} := eq_pair_of_card_two hr hur hvr huv
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu1 hv2
  rw [hreq]
  rcases hu1 with rfl | rfl <;> rcases hv2 with rfl | rfl <;> simp

private lemma both_disjoint_bound {n : ℕ}
    (P Q : Finset (Finset (Fin n)))
    (hP2 : ∀ p ∈ P, p.card = 2)
    (hQ2 : ∀ q ∈ Q, q.card = 2)
    (hPQ : ∀ p ∈ P, ∀ q ∈ Q, ¬ Disjoint p q)
    (p₁ p₂ : Finset (Fin n)) (hp₁ : p₁ ∈ P) (hp₂ : p₂ ∈ P) (hdp : Disjoint p₁ p₂)
    (q₁ q₂ : Finset (Fin n)) (hq₁ : q₁ ∈ Q) (hq₂ : q₂ ∈ Q) (hdq : Disjoint q₁ q₂) :
    P.card + Q.card ≤ 6 := by
  obtain ⟨w, x, hwx, hp₁_eq⟩ := Finset.card_eq_two.mp (hP2 p₁ hp₁)
  obtain ⟨y, z, hyz, hp₂_eq⟩ := Finset.card_eq_two.mp (hP2 p₂ hp₂)
  rw [hp₁_eq, hp₂_eq] at hdp
  have hwy : w ≠ y := fun h =>
    Finset.disjoint_left.mp hdp (by simp : w ∈ ({w, x} : Finset (Fin n))) (by rw [h]; simp)
  have hwz : w ≠ z := fun h =>
    Finset.disjoint_left.mp hdp (by simp : w ∈ ({w, x} : Finset (Fin n))) (by rw [h]; simp)
  have hxy : x ≠ y := fun h =>
    Finset.disjoint_left.mp hdp (by simp : x ∈ ({w, x} : Finset (Fin n))) (by rw [h]; simp)
  have hxz : x ≠ z := fun h =>
    Finset.disjoint_left.mp hdp (by simp : x ∈ ({w, x} : Finset (Fin n))) (by rw [h]; simp)
  have hQ_sub4 : ∀ q ∈ Q, q ∈ ({({w, y} : Finset (Fin n)), {w, z}, {x, y}, {x, z}} : Finset _) := by
    intro q hq
    apply pair_hitting_two_disjoint (hQ2 q hq)
    · rw [← hp₁_eq]; exact hPQ p₁ hp₁ q hq
    · rw [← hp₂_eq]; exact hPQ p₂ hp₂ q hq
    · exact hdp
  have finish : ∀ a b c d : Fin n,
      a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      ({a, b} : Finset (Fin n)) ∈ P → ({c, d} : Finset (Fin n)) ∈ P →
      ({a, c} : Finset (Fin n)) ∈ Q → ({b, d} : Finset (Fin n)) ∈ Q →
      P.card + Q.card ≤ 6 := by
    intro a b c d hab hac had hbc hbd hcd hPab hPcd hQac hQbd
    have hdp' : Disjoint ({a, b} : Finset (Fin n)) ({c, d} : Finset (Fin n)) := by
      rw [Finset.disjoint_left]
      intro t ht1 ht2
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht1 ht2
      rcases ht1 with rfl | rfl <;> rcases ht2 with rfl | rfl <;> contradiction
    have hdq' : Disjoint ({a, c} : Finset (Fin n)) ({b, d} : Finset (Fin n)) := by
      rw [Finset.disjoint_left]
      intro t ht1 ht2
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht1 ht2
      rcases ht1 with rfl | rfl <;> rcases ht2 with rfl | rfl <;> contradiction
    have hPsub : ∀ p ∈ P, p ∈ ({({a, b} : Finset (Fin n)), {a, d}, {c, b}, {c, d}} : Finset _) := by
      intro p hp
      apply pair_hitting_two_disjoint (hP2 p hp)
      · exact fun h => hPQ p hp _ hQac h.symm
      · exact fun h => hPQ p hp _ hQbd h.symm
      · exact hdq'
    have hQsub : ∀ q ∈ Q, q ∈ ({({a, c} : Finset (Fin n)), {a, d}, {b, c}, {b, d}} : Finset _) := by
      intro q hq
      apply pair_hitting_two_disjoint (hQ2 q hq)
      · exact hPQ _ hPab q hq
      · exact hPQ _ hPcd q hq
      · exact hdp'
    have hdisj_ad_bc : Disjoint ({a, d} : Finset (Fin n)) ({b, c} : Finset (Fin n)) := by
      rw [Finset.disjoint_left]
      intro t ht1 ht2
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht1 ht2
      rcases ht1 with rfl | rfl <;> rcases ht2 with rfl | rfl
      · exact hab rfl
      · exact hac rfl
      · exact hbd.symm rfl
      · exact hcd.symm rfl
    have hcb_eq : ({c, b} : Finset (Fin n)) = {b, c} := Finset.pair_comm c b
    have hcard_le2 : ∀ s t : Finset (Fin n), ({s, t} : Finset (Finset (Fin n))).card ≤ 2 := by
      intro s t
      calc ({s, t} : Finset _).card ≤ ({t} : Finset _).card + 1 := Finset.card_insert_le _ _
        _ = 2 := by simp
    have hcard_le3 : ∀ s t u : Finset (Fin n), ({s, t, u} : Finset (Finset (Fin n))).card ≤ 3 := by
      intro s t u
      calc ({s, t, u} : Finset _).card ≤ ({t, u} : Finset _).card + 1 := Finset.card_insert_le _ _
        _ ≤ 2 + 1 := Nat.add_le_add_right (hcard_le2 t u) 1
        _ = 3 := rfl
    have hcard_le4 : ∀ s t u v : Finset (Fin n),
        ({s, t, u, v} : Finset (Finset (Fin n))).card ≤ 4 := by
      intro s t u v
      calc ({s, t, u, v} : Finset _).card ≤ ({t, u, v} : Finset _).card + 1 := Finset.card_insert_le _ _
        _ ≤ 3 + 1 := Nat.add_le_add_right (hcard_le3 t u v) 1
        _ = 4 := rfl
    by_cases h1 : ({a, d} : Finset (Fin n)) ∈ P
    · have hQ_no_bc : ({b, c} : Finset (Fin n)) ∉ Q :=
        fun hmem => hPQ _ h1 _ hmem hdisj_ad_bc
      by_cases h2 : ({b, c} : Finset (Fin n)) ∈ P
      · have hQ_no_ad : ({a, d} : Finset (Fin n)) ∉ Q :=
          fun hmem => hPQ _ h2 _ hmem hdisj_ad_bc.symm
        have hPle : P.card ≤ 4 :=
          le_trans (Finset.card_le_card hPsub) (hcard_le4 _ _ _ _)
        have hQsub2 : Q ⊆ {({a, c} : Finset (Fin n)), {b, d}} := by
          intro q hq
          have h := hQsub q hq
          simp only [Finset.mem_insert, Finset.mem_singleton] at h ⊢
          rcases h with rfl | rfl | rfl | rfl
          · left; rfl
          · exact absurd hq hQ_no_ad
          · exact absurd hq hQ_no_bc
          · right; rfl
        have hQle : Q.card ≤ 2 :=
          le_trans (Finset.card_le_card hQsub2) (hcard_le2 _ _)
        omega
      · have hPsub3 : P ⊆ {({a, b} : Finset (Fin n)), {a, d}, {c, d}} := by
          intro p hp
          have h := hPsub p hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at h ⊢
          rcases h with rfl | rfl | rfl | rfl
          · left; rfl
          · right; left; rfl
          · rw [hcb_eq] at hp; exact absurd hp h2
          · right; right; rfl
        have hQsub3 : Q ⊆ {({a, c} : Finset (Fin n)), {a, d}, {b, d}} := by
          intro q hq
          have h := hQsub q hq
          simp only [Finset.mem_insert, Finset.mem_singleton] at h ⊢
          rcases h with rfl | rfl | rfl | rfl
          · left; rfl
          · right; left; rfl
          · exact absurd hq hQ_no_bc
          · right; right; rfl
        have hPle : P.card ≤ 3 := le_trans (Finset.card_le_card hPsub3) (hcard_le3 _ _ _)
        have hQle : Q.card ≤ 3 := le_trans (Finset.card_le_card hQsub3) (hcard_le3 _ _ _)
        omega
    · by_cases h2 : ({b, c} : Finset (Fin n)) ∈ P
      · have hQ_no_ad : ({a, d} : Finset (Fin n)) ∉ Q :=
          fun hmem => hPQ _ h2 _ hmem hdisj_ad_bc.symm
        have hPsub3 : P ⊆ {({a, b} : Finset (Fin n)), {c, b}, {c, d}} := by
          intro p hp
          have h := hPsub p hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at h ⊢
          rcases h with rfl | rfl | rfl | rfl
          · left; rfl
          · exact absurd hp h1
          · right; left; rfl
          · right; right; rfl
        have hQsub3 : Q ⊆ {({a, c} : Finset (Fin n)), {b, c}, {b, d}} := by
          intro q hq
          have h := hQsub q hq
          simp only [Finset.mem_insert, Finset.mem_singleton] at h ⊢
          rcases h with rfl | rfl | rfl | rfl
          · left; rfl
          · exact absurd hq hQ_no_ad
          · right; left; rfl
          · right; right; rfl
        have hPle : P.card ≤ 3 := le_trans (Finset.card_le_card hPsub3) (hcard_le3 _ _ _)
        have hQle : Q.card ≤ 3 := le_trans (Finset.card_le_card hQsub3) (hcard_le3 _ _ _)
        omega
      · have hPsub2 : P ⊆ {({a, b} : Finset (Fin n)), {c, d}} := by
          intro p hp
          have h := hPsub p hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at h ⊢
          rcases h with rfl | rfl | rfl | rfl
          · left; rfl
          · exact absurd hp h1
          · rw [hcb_eq] at hp; exact absurd hp h2
          · right; rfl
        have hPle : P.card ≤ 2 := le_trans (Finset.card_le_card hPsub2) (hcard_le2 _ _)
        have hQle : Q.card ≤ 4 := le_trans (Finset.card_le_card hQsub) (hcard_le4 _ _ _ _)
        omega
  have hq₁_mem := hQ_sub4 q₁ hq₁
  have hq₂_mem := hQ_sub4 q₂ hq₂
  simp only [Finset.mem_insert, Finset.mem_singleton] at hq₁_mem hq₂_mem
  have hP1 : ({w, x} : Finset (Fin n)) ∈ P := hp₁_eq ▸ hp₁
  have hP2' : ({y, z} : Finset (Fin n)) ∈ P := hp₂_eq ▸ hp₂
  have hP2_swap : ({z, y} : Finset (Fin n)) ∈ P := by rwa [Finset.pair_comm]
  rcases hq₁_mem with rfl | rfl | rfl | rfl <;> rcases hq₂_mem with rfl | rfl | rfl | rfl
  · exact absurd (by simp : w ∈ ({w, y} : Finset (Fin n))) (Finset.disjoint_left.mp hdq (by simp))
  · exact absurd (by simp : w ∈ ({w, z} : Finset (Fin n))) (Finset.disjoint_left.mp hdq (by simp))
  · exact absurd (by simp : y ∈ ({x, y} : Finset (Fin n)))
      (Finset.disjoint_left.mp hdq (by simp : y ∈ ({w, y} : Finset (Fin n))))
  · exact finish w x y z hwx hwy hwz hxy hxz hyz hP1 hP2' hq₁ hq₂
  · exact absurd (by simp : w ∈ ({w, y} : Finset (Fin n))) (Finset.disjoint_left.mp hdq (by simp))
  · exact absurd (by simp : w ∈ ({w, z} : Finset (Fin n))) (Finset.disjoint_left.mp hdq (by simp))
  · exact finish w x z y hwx hwz hwy hxz hxy hyz.symm hP1 hP2_swap hq₁ hq₂
  · exact absurd (by simp : z ∈ ({x, z} : Finset (Fin n)))
      (Finset.disjoint_left.mp hdq (by simp : z ∈ ({w, z} : Finset (Fin n))))
  · exact absurd (by simp : y ∈ ({w, y} : Finset (Fin n)))
      (Finset.disjoint_left.mp hdq (by simp : y ∈ ({x, y} : Finset (Fin n))))
  · exact finish w x z y hwx hwz hwy hxz hxy hyz.symm hP1 hP2_swap hq₂ hq₁
  · exact absurd (by simp : x ∈ ({x, y} : Finset (Fin n))) (Finset.disjoint_left.mp hdq (by simp))
  · exact absurd (by simp : x ∈ ({x, z} : Finset (Fin n))) (Finset.disjoint_left.mp hdq (by simp))
  · exact finish w x y z hwx hwy hwz hxy hxz hyz hP1 hP2' hq₂ hq₁
  · exact absurd (by simp : z ∈ ({w, z} : Finset (Fin n)))
      (Finset.disjoint_left.mp hdq (by simp : z ∈ ({x, z} : Finset (Fin n))))
  · exact absurd (by simp : x ∈ ({x, y} : Finset (Fin n))) (Finset.disjoint_left.mp hdq (by simp))
  · exact absurd (by simp : x ∈ ({x, z} : Finset (Fin n))) (Finset.disjoint_left.mp hdq (by simp))

private lemma cross_inter_pairs_le_six {n : ℕ} (A : Finset (Fin n)) (hA : A.card = 3)
    (P Q : Finset (Finset (Fin n)))
    (hP : ∀ p ∈ P, p.card = 2 ∧ ¬ Disjoint p A)
    (hQ : ∀ q ∈ Q, q.card = 2 ∧ ¬ Disjoint q A)
    (hPQ : ∀ p ∈ P, ∀ q ∈ Q, ¬ Disjoint p q)
    (hP_noA : ∀ a ∈ A, ∃ p ∈ P, a ∉ p)
    (hQ_noA : ∀ a ∈ A, ∃ q ∈ Q, a ∉ q) :
    P.card + Q.card ≤ 6 := by
  have hQP : ∀ q ∈ Q, ∀ p ∈ P, ¬ Disjoint q p :=
    fun q hq p hp h => hPQ p hp q hq h.symm
  have hPne : P.Nonempty := by
    obtain ⟨a, haA⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
    obtain ⟨p, hpP, _⟩ := hP_noA a haA
    exact ⟨p, hpP⟩
  have hQne : Q.Nonempty := by
    obtain ⟨a, haA⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
    obtain ⟨q, hqQ, _⟩ := hQ_noA a haA
    exact ⟨q, hqQ⟩
  by_cases hPs : ∃ x : Fin n, ∀ p ∈ P, x ∈ p
  · obtain ⟨x, hx⟩ := hPs
    exact star_bound A hA P Q hP hQ hPQ hP_noA x hx
  · by_cases hPi : ∀ p₁ ∈ P, ∀ p₂ ∈ P, ¬ Disjoint p₁ p₂
    · exact triangle_bound P Q (fun p hp => (hP p hp).1) (fun q hq => (hQ q hq).1)
        hPQ hPne hPi hPs
    · by_cases hQs : ∃ x : Fin n, ∀ q ∈ Q, x ∈ q
      · obtain ⟨x, hx⟩ := hQs
        have h := star_bound A hA Q P hQ hP hQP hQ_noA x hx
        omega
      · by_cases hQi : ∀ q₁ ∈ Q, ∀ q₂ ∈ Q, ¬ Disjoint q₁ q₂
        · have h := triangle_bound Q P (fun q hq => (hQ q hq).1) (fun p hp => (hP p hp).1)
            hQP hQne hQi hQs
          omega
        · push Not at hPi hQi
          obtain ⟨p₁, hp₁, p₂, hp₂, hdp⟩ := hPi
          obtain ⟨q₁, hq₁, q₂, hq₂, hdq⟩ := hQi
          exact both_disjoint_bound P Q (fun p hp => (hP p hp).1) (fun q hq => (hQ q hq).1)
            hPQ p₁ p₂ hp₁ hp₂ hdp q₁ q₂ hq₁ hq₂ hdq

private lemma case_codeg_three {n : ℕ} (edges : Finset (Finset (Fin n)))
    (h3 : ∀ e ∈ edges, e.card = 3)
    (hinter : ∀ e ∈ edges, ∀ f ∈ edges, ¬ Disjoint e f)
    (havoid : ∀ deleted : Finset (Fin n), deleted.card ≤ 2 → ∃ e ∈ edges, Disjoint e deleted)
    (u v : Fin n) (huv : u ≠ v)
    (hcodeg : (edges.filter (fun f => u ∈ f ∧ v ∈ f)).card = 3) :
    edges.card ≤ 10 := by
  set E_uv := edges.filter (fun f => u ∈ f ∧ v ∈ f)
  set E_none := edges.filter (fun f => u ∉ f ∧ v ∉ f)
  set E_u := edges.filter (fun f => u ∈ f ∧ v ∉ f)
  set E_v := edges.filter (fun f => u ∉ f ∧ v ∈ f)
  have hpart : edges.card = E_uv.card + E_none.card + E_u.card + E_v.card := by
    have h1 := (card_filter_add_card_filter_not edges (fun f => u ∈ f)).symm
    have h2 := (card_filter_add_card_filter_not (edges.filter (fun f => u ∈ f))
      (fun f => v ∈ f)).symm
    have h3' := (card_filter_add_card_filter_not (edges.filter (fun f => u ∉ f))
      (fun f => v ∈ f)).symm
    simp only [Finset.filter_filter] at h2 h3'
    change edges.card = (edges.filter (fun f => u ∈ f)).card +
      (edges.filter (fun f => u ∉ f)).card at h1
    change (edges.filter (fun f => u ∈ f)).card = E_uv.card + E_u.card at h2
    change (edges.filter (fun f => u ∉ f)).card = E_v.card + E_none.card at h3'
    omega
  have hdel_uv : ({u, v} : Finset (Fin n)).card ≤ 2 := by rw [Finset.card_pair huv]
  obtain ⟨A, hA_ed, hA_disj⟩ := havoid {u, v} hdel_uv
  have huA : u ∉ A := fun h => Finset.disjoint_left.mp hA_disj h (by simp)
  have hvA : v ∉ A := fun h => Finset.disjoint_left.mp hA_disj h (by simp)
  have hA3 : A.card = 3 := h3 A hA_ed
  have hEuv_sub : E_uv ⊆ A.image (fun a => {u, v, a}) := by
    intro f hf
    simp only [E_uv, Finset.mem_filter] at hf
    obtain ⟨hf_ed, huf, hvf⟩ := hf
    obtain ⟨a, haf, haA⟩ := Finset.not_disjoint_iff.mp (hinter f hf_ed A hA_ed)
    have hau : a ≠ u := fun h => huA (h ▸ haA)
    have hav : a ≠ v := fun h => hvA (h ▸ haA)
    have hfeq : f = {u, v, a} :=
      eq_triple_of_card_three (h3 f hf_ed) huf hvf haf huv hau.symm hav.symm
    exact Finset.mem_image.mpr ⟨a, haA, hfeq.symm⟩
  have hEuv_eq : E_uv = A.image (fun a => ({u, v, a} : Finset (Fin n))) := by
    apply Finset.eq_of_subset_of_card_le hEuv_sub
    calc
      (A.image (fun a => ({u, v, a} : Finset (Fin n)))).card ≤ A.card := Finset.card_image_le
      _ = 3 := hA3
      _ = E_uv.card := hcodeg.symm
  have hE_none_eq : E_none = {A} := by
    ext e
    simp only [E_none, Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨he_ed, hue, hve⟩
      have hAe : A ⊆ e := by
        intro a haA
        have hmem : ({u, v, a} : Finset (Fin n)) ∈ edges := by
          have : ({u, v, a} : Finset (Fin n)) ∈ E_uv := by
            rw [hEuv_eq]
            exact Finset.mem_image.mpr ⟨a, haA, rfl⟩
          exact (Finset.mem_filter.mp this).1
        obtain ⟨w, hwe, hw3⟩ := Finset.not_disjoint_iff.mp (hinter e he_ed _ hmem)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw3
        rcases hw3 with rfl | rfl | rfl
        · exact absurd hwe hue
        · exact absurd hwe hve
        · exact hwe
      exact (Finset.eq_of_subset_of_card_le hAe (by rw [h3 e he_ed, hA3])).symm
    · rintro rfl
      exact ⟨hA_ed, huA, hvA⟩
  have hEnone_card : E_none.card = 1 := by rw [hE_none_eq]; simp
  set P := E_u.image (fun f => f.erase u)
  set Q := E_v.image (fun f => f.erase v)
  have hP_card : P.card = E_u.card :=
    card_image_erase_eq E_u u (fun f hf => (Finset.mem_filter.mp hf).2.1)
  have hQ_card : Q.card = E_v.card :=
    card_image_erase_eq E_v v (fun f hf => (Finset.mem_filter.mp hf).2.2)
  have hP_prop : ∀ p ∈ P, p.card = 2 ∧ ¬ Disjoint p A := by
    intro p hp
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hp
    simp only [E_u, Finset.mem_filter] at hf
    obtain ⟨hf_ed, huf, _⟩ := hf
    refine ⟨by rw [Finset.card_erase_of_mem huf, h3 f hf_ed], ?_⟩
    obtain ⟨a, haf, haA⟩ := Finset.not_disjoint_iff.mp (hinter f hf_ed A hA_ed)
    have hau : a ≠ u := fun h => huA (h ▸ haA)
    exact Finset.not_disjoint_iff.mpr ⟨a, Finset.mem_erase.mpr ⟨hau, haf⟩, haA⟩
  have hQ_prop : ∀ q ∈ Q, q.card = 2 ∧ ¬ Disjoint q A := by
    intro q hq
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hq
    simp only [E_v, Finset.mem_filter] at hg
    obtain ⟨hg_ed, _, hvg⟩ := hg
    refine ⟨by rw [Finset.card_erase_of_mem hvg, h3 g hg_ed], ?_⟩
    obtain ⟨a, hag, haA⟩ := Finset.not_disjoint_iff.mp (hinter g hg_ed A hA_ed)
    have hav : a ≠ v := fun h => hvA (h ▸ haA)
    exact Finset.not_disjoint_iff.mpr ⟨a, Finset.mem_erase.mpr ⟨hav, hag⟩, haA⟩
  have hPQ : ∀ p ∈ P, ∀ q ∈ Q, ¬ Disjoint p q := by
    intro p hp q hq
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hq
    simp only [E_u, E_v, Finset.mem_filter] at hf hg
    obtain ⟨hf_ed, _, hvf⟩ := hf
    obtain ⟨hg_ed, hug, _⟩ := hg
    obtain ⟨w, hwf, hwg⟩ := Finset.not_disjoint_iff.mp (hinter f hf_ed g hg_ed)
    have hwu : w ≠ u := fun h => hug (h ▸ hwg)
    have hwv : w ≠ v := fun h => hvf (h ▸ hwf)
    exact Finset.not_disjoint_iff.mpr
      ⟨w, Finset.mem_erase.mpr ⟨hwu, hwf⟩, Finset.mem_erase.mpr ⟨hwv, hwg⟩⟩
  have hP_noA : ∀ a ∈ A, ∃ p ∈ P, a ∉ p := by
    intro a haA
    have hdel : ({v, a} : Finset (Fin n)).card ≤ 2 := by
      calc ({v, a} : Finset (Fin n)).card ≤ ({a} : Finset (Fin n)).card + 1 := Finset.card_insert_le _ _
        _ = 2 := by simp
    obtain ⟨f, hf_ed, hf_disj⟩ := havoid {v, a} hdel
    have hvf : v ∉ f := fun h => Finset.disjoint_left.mp hf_disj h (by simp)
    have haf : a ∉ f := fun h => Finset.disjoint_left.mp hf_disj h (by simp)
    have huf : u ∈ f := by
      by_contra huf
      have hf_none : f ∈ E_none := Finset.mem_filter.mpr ⟨hf_ed, huf, hvf⟩
      rw [hE_none_eq, Finset.mem_singleton] at hf_none
      rw [hf_none] at haf
      exact haf haA
    have hfEu : f ∈ E_u := Finset.mem_filter.mpr ⟨hf_ed, huf, hvf⟩
    exact ⟨f.erase u, Finset.mem_image.mpr ⟨f, hfEu, rfl⟩,
      fun h => haf (Finset.mem_of_mem_erase h)⟩
  have hQ_noA : ∀ a ∈ A, ∃ q ∈ Q, a ∉ q := by
    intro a haA
    have hdel : ({u, a} : Finset (Fin n)).card ≤ 2 := by
      calc ({u, a} : Finset (Fin n)).card ≤ ({a} : Finset (Fin n)).card + 1 := Finset.card_insert_le _ _
        _ = 2 := by simp
    obtain ⟨g, hg_ed, hg_disj⟩ := havoid {u, a} hdel
    have hug : u ∉ g := fun h => Finset.disjoint_left.mp hg_disj h (by simp)
    have hag : a ∉ g := fun h => Finset.disjoint_left.mp hg_disj h (by simp)
    have hvg : v ∈ g := by
      by_contra hvg
      have hg_none : g ∈ E_none := Finset.mem_filter.mpr ⟨hg_ed, hug, hvg⟩
      rw [hE_none_eq, Finset.mem_singleton] at hg_none
      rw [hg_none] at hag
      exact hag haA
    have hgEv : g ∈ E_v := Finset.mem_filter.mpr ⟨hg_ed, hug, hvg⟩
    exact ⟨g.erase v, Finset.mem_image.mpr ⟨g, hgEv, rfl⟩,
      fun h => hag (Finset.mem_of_mem_erase h)⟩
  have hPQ_le : P.card + Q.card ≤ 6 :=
    cross_inter_pairs_le_six A hA3 P Q hP_prop hQ_prop hPQ hP_noA hQ_noA
  omega

/-! ### Max codegree ≤ 2 cases -/

private lemma deg_le_six {n : ℕ} (edges : Finset (Finset (Fin n)))
    (h3 : ∀ e ∈ edges, e.card = 3)
    (hinter : ∀ e ∈ edges, ∀ f ∈ edges, ¬ Disjoint e f)
    (havoid : ∀ deleted : Finset (Fin n), deleted.card ≤ 2 → ∃ e ∈ edges, Disjoint e deleted)
    (hcodeg2 : ∀ u v : Fin n, u ≠ v → (edges.filter (fun f => u ∈ f ∧ v ∈ f)).card ≤ 2)
    (v : Fin n) :
    (edges.filter (fun f => v ∈ f)).card ≤ 6 := by
  obtain ⟨e, he_ed, he_disj⟩ := havoid {v} (by simp)
  have hve : v ∉ e := fun h => Finset.disjoint_left.mp he_disj h (Finset.mem_singleton_self v)
  have hsub : edges.filter (fun f => v ∈ f) ⊆
      e.biUnion (fun a => edges.filter (fun f => v ∈ f ∧ a ∈ f)) := by
    intro f hf
    simp only [Finset.mem_filter] at hf
    obtain ⟨hf_ed, hvf⟩ := hf
    obtain ⟨a, haf, hae⟩ := Finset.not_disjoint_iff.mp (hinter f hf_ed e he_ed)
    exact Finset.mem_biUnion.mpr ⟨a, hae, Finset.mem_filter.mpr ⟨hf_ed, hvf, haf⟩⟩
  calc
    (edges.filter (fun f => v ∈ f)).card
        ≤ (e.biUnion (fun a => edges.filter (fun f => v ∈ f ∧ a ∈ f))).card :=
          Finset.card_le_card hsub
    _ ≤ ∑ a ∈ e, (edges.filter (fun f => v ∈ f ∧ a ∈ f)).card := Finset.card_biUnion_le
    _ ≤ ∑ _a ∈ e, 2 := by
      apply Finset.sum_le_sum
      intro a hae
      exact hcodeg2 v a (fun h => hve (h ▸ hae))
    _ = 6 := by simp [h3 e he_ed]

private lemma case_max_deg_le_four {n : ℕ} (edges : Finset (Finset (Fin n)))
    (h3 : ∀ e ∈ edges, e.card = 3)
    (hinter : ∀ e ∈ edges, ∀ f ∈ edges, ¬ Disjoint e f)
    (havoid : ∀ deleted : Finset (Fin n), deleted.card ≤ 2 → ∃ e ∈ edges, Disjoint e deleted)
    (hdeg4 : ∀ v : Fin n, (edges.filter (fun f => v ∈ f)).card ≤ 4) :
    edges.card ≤ 10 := by
  obtain ⟨e, he_ed, _⟩ := havoid ∅ (by simp)
  have hsub : edges.erase e ⊆ e.biUnion (fun a => (edges.filter (fun f => a ∈ f)).erase e) := by
    intro f hf
    obtain ⟨hfne, hf_ed⟩ := Finset.mem_erase.mp hf
    obtain ⟨a, haf, hae⟩ := Finset.not_disjoint_iff.mp (hinter f hf_ed e he_ed)
    exact Finset.mem_biUnion.mpr
      ⟨a, hae, Finset.mem_erase.mpr ⟨hfne, Finset.mem_filter.mpr ⟨hf_ed, haf⟩⟩⟩
  have herase : (edges.erase e).card ≤ 9 := by
    calc
      (edges.erase e).card
          ≤ (e.biUnion (fun a => (edges.filter (fun f => a ∈ f)).erase e)).card :=
            Finset.card_le_card hsub
      _ ≤ ∑ a ∈ e, ((edges.filter (fun f => a ∈ f)).erase e).card := Finset.card_biUnion_le
      _ ≤ ∑ _a ∈ e, 3 := by
        apply Finset.sum_le_sum
        intro a hae
        have he_mem : e ∈ edges.filter (fun f => a ∈ f) := Finset.mem_filter.mpr ⟨he_ed, hae⟩
        rw [Finset.card_erase_of_mem he_mem]
        have := hdeg4 a
        omega
      _ = 9 := by simp [h3 e he_ed]
  have hcard := Finset.card_erase_of_mem he_ed
  omega

private lemma covers2_card_le_three {n : ℕ}
    (H : Finset (Finset (Fin n)))
    (hH2 : ∀ p ∈ H, p.card = 2)
    (hHcard : H.card = 3)
    (hHdeg : ∀ x : Fin n, (H.filter (fun p => x ∈ p)).card ≤ 2)
    (C : Finset (Finset (Fin n)))
    (hC2 : ∀ s ∈ C, s.card = 2)
    (hCcov : ∀ s ∈ C, ∀ p ∈ H, ¬ Disjoint s p) :
    C.card ≤ 3 := by
  by_cases hCne : C.Nonempty
  · obtain ⟨s₀, hs₀⟩ := hCne
    have hsum : 3 ≤ ∑ x ∈ s₀, (H.filter (fun p => x ∈ p)).card := by
      rw [← hHcard]
      exact card_le_sum_deg_of_cover H s₀ (hCcov s₀ hs₀)
    have hex_w : ∃ w ∈ s₀, (H.filter (fun p => w ∈ p)).card = 2 := by
      by_contra hnone
      push Not at hnone
      have hle : ∑ x ∈ s₀, (H.filter (fun p => x ∈ p)).card ≤ ∑ _x ∈ s₀, 1 := by
        apply Finset.sum_le_sum
        intro x hxs
        have h1 := hHdeg x
        have h2 := hnone x hxs
        omega
      simp only [Finset.sum_const, smul_eq_mul, mul_one, hC2 s₀ hs₀] at hle
      omega
    obtain ⟨w, _, hw_deg⟩ := hex_w
    set Hw := H.filter (fun p => w ∈ p)
    set Hnw := H.filter (fun p => w ∉ p)
    have hHnw_card : Hnw.card = 1 := by
      have h := card_filter_add_card_filter_not H (fun p => w ∈ p)
      change Hw.card + Hnw.card = H.card at h
      omega
    obtain ⟨q, hq_eq⟩ := Finset.card_eq_one.mp hHnw_card
    have hq_mem : q ∈ Hnw := by rw [hq_eq]; exact Finset.mem_singleton_self q
    have hqH : q ∈ H := (Finset.mem_filter.mp hq_mem).1
    have hw_not_q : w ∉ q := (Finset.mem_filter.mp hq_mem).2
    obtain ⟨p₁, p₂, hp12, hHw_eq⟩ := Finset.card_eq_two.mp hw_deg
    have hp₁_mem : p₁ ∈ Hw := by rw [hHw_eq]; simp
    have hp₂_mem : p₂ ∈ Hw := by rw [hHw_eq]; simp
    have hp₁H : p₁ ∈ H := (Finset.mem_filter.mp hp₁_mem).1
    have hw_p₁ : w ∈ p₁ := (Finset.mem_filter.mp hp₁_mem).2
    have hp₂H : p₂ ∈ H := (Finset.mem_filter.mp hp₂_mem).1
    have hw_p₂ : w ∈ p₂ := (Finset.mem_filter.mp hp₂_mem).2
    obtain ⟨a, haw, hp₁_eq⟩ := exists_other_of_card_two (hH2 p₁ hp₁H) hw_p₁
    obtain ⟨b, hbw, hp₂_eq⟩ := exists_other_of_card_two (hH2 p₂ hp₂H) hw_p₂
    have hab : a ≠ b := by
      intro h
      apply hp12
      rw [hp₁_eq, hp₂_eq, h]
    have hCin_sub : C.filter (fun s => w ∈ s) ⊆ q.image (fun z => {w, z}) := by
      intro s hs
      simp only [Finset.mem_filter] at hs
      obtain ⟨hsC, hws⟩ := hs
      obtain ⟨z, hzs, hzq⟩ := Finset.not_disjoint_iff.mp (hCcov s hsC q hqH)
      have hzw : z ≠ w := fun h => hw_not_q (h ▸ hzq)
      have hseq : s = {w, z} := eq_pair_of_card_two (hC2 s hsC) hws hzs hzw.symm
      exact Finset.mem_image.mpr ⟨z, hzq, hseq.symm⟩
    have hCin_card : (C.filter (fun s => w ∈ s)).card ≤ 2 := by
      calc
        (C.filter (fun s => w ∈ s)).card ≤ (q.image (fun z => {w, z})).card :=
          Finset.card_le_card hCin_sub
        _ ≤ q.card := Finset.card_image_le
        _ = 2 := hH2 q hqH
    have hCout_sub : C.filter (fun s => w ∉ s) ⊆ {{a, b}} := by
      intro s hs
      simp only [Finset.mem_filter, Finset.mem_singleton] at hs ⊢
      obtain ⟨hsC, hws⟩ := hs
      obtain ⟨u, hus, hup₁⟩ := Finset.not_disjoint_iff.mp (hCcov s hsC p₁ hp₁H)
      rw [hp₁_eq] at hup₁
      simp only [Finset.mem_insert, Finset.mem_singleton] at hup₁
      have has : a ∈ s := by
        rcases hup₁ with rfl | rfl
        · exact absurd hus hws
        · exact hus
      obtain ⟨v, hvs, hvp₂⟩ := Finset.not_disjoint_iff.mp (hCcov s hsC p₂ hp₂H)
      rw [hp₂_eq] at hvp₂
      simp only [Finset.mem_insert, Finset.mem_singleton] at hvp₂
      have hbs : b ∈ s := by
        rcases hvp₂ with rfl | rfl
        · exact absurd hvs hws
        · exact hvs
      exact eq_pair_of_card_two (hC2 s hsC) has hbs hab
    have hCout_card : (C.filter (fun s => w ∉ s)).card ≤ 1 := by
      calc
        (C.filter (fun s => w ∉ s)).card ≤ ({{a, b}} : Finset (Finset (Fin n))).card :=
          Finset.card_le_card hCout_sub
        _ = 1 := Finset.card_singleton _
    have hCpart := card_filter_add_card_filter_not C (fun s => w ∈ s)
    omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hCne]
    simp

private lemma covers3_card_le_five {n : ℕ}
    (G : Finset (Finset (Fin n)))
    (hG2 : ∀ p ∈ G, p.card = 2)
    (hGcard : G.card = 5)
    (hGdeg : ∀ x : Fin n, (G.filter (fun p => x ∈ p)).card ≤ 2)
    (C : Finset (Finset (Fin n)))
    (hC3 : ∀ e ∈ C, e.card = 3)
    (hCcov : ∀ e ∈ C, ∀ p ∈ G, ¬ Disjoint e p) :
    C.card ≤ 5 := by
  by_cases hCne : C.Nonempty
  · obtain ⟨e₀, he₀⟩ := hCne
    have hsum : 5 ≤ ∑ x ∈ e₀, (G.filter (fun p => x ∈ p)).card := by
      rw [← hGcard]
      exact card_le_sum_deg_of_cover G e₀ (hCcov e₀ he₀)
    have hex_u : ∃ u ∈ e₀, (G.filter (fun p => u ∈ p)).card = 2 := by
      by_contra hnone
      push Not at hnone
      have hle : ∑ x ∈ e₀, (G.filter (fun p => x ∈ p)).card ≤ ∑ _x ∈ e₀, 1 := by
        apply Finset.sum_le_sum
        intro x hxe
        have h1 := hGdeg x
        have h2 := hnone x hxe
        omega
      simp only [Finset.sum_const, smul_eq_mul, mul_one, hC3 e₀ he₀] at hle
      omega
    obtain ⟨u, _, hu_deg⟩ := hex_u
    set Gu := G.filter (fun p => u ∈ p)
    set H := G.filter (fun p => u ∉ p)
    have hHcard : H.card = 3 := by
      have h := card_filter_add_card_filter_not G (fun p => u ∈ p)
      change Gu.card + H.card = G.card at h
      omega
    have hH2 : ∀ p ∈ H, p.card = 2 := fun p hp => hG2 p (Finset.mem_filter.mp hp).1
    have hHdeg : ∀ x : Fin n, (H.filter (fun p => x ∈ p)).card ≤ 2 := by
      intro x
      calc
        (H.filter (fun p => x ∈ p)).card ≤ (G.filter (fun p => x ∈ p)).card :=
          Finset.card_le_card (fun p hp => by
            simp only [H, Finset.mem_filter] at hp ⊢
            exact ⟨hp.1.1, hp.2⟩)
        _ ≤ 2 := hGdeg x
    set Cin := C.filter (fun e => u ∈ e)
    set Cin' := Cin.image (fun e => e.erase u)
    have hCin_card : Cin.card ≤ 3 := by
      have heq : Cin'.card = Cin.card :=
        card_image_erase_eq Cin u (fun e he => (Finset.mem_filter.mp he).2)
      rw [← heq]
      apply covers2_card_le_three H hH2 hHcard hHdeg Cin'
      · intro s hs
        obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hs
        simp only [Cin, Finset.mem_filter] at he
        rw [Finset.card_erase_of_mem he.2, hC3 e he.1]
      · intro s hs p hp
        obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hs
        simp only [Cin, Finset.mem_filter] at he
        simp only [H, Finset.mem_filter] at hp
        obtain ⟨x, hxe, hxp⟩ := Finset.not_disjoint_iff.mp (hCcov e he.1 p hp.1)
        have hxu : x ≠ u := fun h => hp.2 (h ▸ hxp)
        exact Finset.not_disjoint_iff.mpr ⟨x, Finset.mem_erase.mpr ⟨hxu, hxe⟩, hxp⟩
    obtain ⟨p₁, p₂, hp12, hGu_eq⟩ := Finset.card_eq_two.mp hu_deg
    have hp₁_mem : p₁ ∈ Gu := by rw [hGu_eq]; simp
    have hp₂_mem : p₂ ∈ Gu := by rw [hGu_eq]; simp
    have hp₁G : p₁ ∈ G := (Finset.mem_filter.mp hp₁_mem).1
    have hu_p₁ : u ∈ p₁ := (Finset.mem_filter.mp hp₁_mem).2
    have hp₂G : p₂ ∈ G := (Finset.mem_filter.mp hp₂_mem).1
    have hu_p₂ : u ∈ p₂ := (Finset.mem_filter.mp hp₂_mem).2
    obtain ⟨a, hau, hp₁_eq⟩ := exists_other_of_card_two (hG2 p₁ hp₁G) hu_p₁
    obtain ⟨b, hbu, hp₂_eq⟩ := exists_other_of_card_two (hG2 p₂ hp₂G) hu_p₂
    have hab : a ≠ b := by
      intro h
      apply hp12
      rw [hp₁_eq, hp₂_eq, h]
    have hex_q : ∃ q ∈ G, a ∉ q ∧ b ∉ q := by
      by_contra hnone
      push Not at hnone
      have hGsub : G ⊆ G.filter (fun p => a ∈ p) ∪ G.filter (fun p => b ∈ p) := by
        intro p hpG
        by_cases hap : a ∈ p
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hpG, hap⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hpG, hnone p hpG hap⟩)
      have hle : G.card ≤ (G.filter (fun p => a ∈ p)).card + (G.filter (fun p => b ∈ p)).card :=
        le_trans (Finset.card_le_card hGsub) (Finset.card_union_le _ _)
      have ha2 := hGdeg a
      have hb2 := hGdeg b
      omega
    obtain ⟨q, hqG, haq, hbq⟩ := hex_q
    have hCout_sub : C.filter (fun e => u ∉ e) ⊆ q.image (fun z => {a, b, z}) := by
      intro e he
      simp only [Finset.mem_filter] at he
      obtain ⟨heC, hue⟩ := he
      obtain ⟨w₁, hw₁e, hw₁p⟩ := Finset.not_disjoint_iff.mp (hCcov e heC p₁ hp₁G)
      rw [hp₁_eq] at hw₁p
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw₁p
      have hae : a ∈ e := by
        rcases hw₁p with rfl | rfl
        · exact absurd hw₁e hue
        · exact hw₁e
      obtain ⟨w₂, hw₂e, hw₂p⟩ := Finset.not_disjoint_iff.mp (hCcov e heC p₂ hp₂G)
      rw [hp₂_eq] at hw₂p
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw₂p
      have hbe : b ∈ e := by
        rcases hw₂p with rfl | rfl
        · exact absurd hw₂e hue
        · exact hw₂e
      obtain ⟨z, hze, hzq⟩ := Finset.not_disjoint_iff.mp (hCcov e heC q hqG)
      have hza : z ≠ a := fun h => haq (h ▸ hzq)
      have hzb : z ≠ b := fun h => hbq (h ▸ hzq)
      have heeq : e = {a, b, z} :=
        eq_triple_of_card_three (hC3 e heC) hae hbe hze hab hza.symm hzb.symm
      exact Finset.mem_image.mpr ⟨z, hzq, heeq.symm⟩
    have hCout_card : (C.filter (fun e => u ∉ e)).card ≤ 2 := by
      calc
        (C.filter (fun e => u ∉ e)).card ≤ (q.image (fun z => {a, b, z})).card :=
          Finset.card_le_card hCout_sub
        _ ≤ q.card := Finset.card_image_le
        _ = 2 := hG2 q hqG
    have hCpart := card_filter_add_card_filter_not C (fun e => u ∈ e)
    change Cin.card + (C.filter (fun e => u ∉ e)).card = C.card at hCpart
    omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hCne]
    simp

private lemma link_graph_props {n : ℕ} (edges : Finset (Finset (Fin n)))
    (h3 : ∀ e ∈ edges, e.card = 3)
    (hinter : ∀ e ∈ edges, ∀ f ∈ edges, ¬ Disjoint e f)
    (hcodeg2 : ∀ u v : Fin n, u ≠ v → (edges.filter (fun f => u ∈ f ∧ v ∈ f)).card ≤ 2)
    (v : Fin n) :
    ((edges.filter (fun f => v ∈ f)).image (fun f => f.erase v)).card =
      (edges.filter (fun f => v ∈ f)).card ∧
    (∀ p ∈ (edges.filter (fun f => v ∈ f)).image (fun f => f.erase v), p.card = 2) ∧
    (∀ x : Fin n,
      (((edges.filter (fun f => v ∈ f)).image (fun f => f.erase v)).filter (fun p => x ∈ p)).card ≤ 2) ∧
    (∀ e ∈ edges.filter (fun f => v ∉ f),
      ∀ p ∈ (edges.filter (fun f => v ∈ f)).image (fun f => f.erase v), ¬ Disjoint e p) := by
  set Ev := edges.filter (fun f => v ∈ f)
  set G := Ev.image (fun f => f.erase v)
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact card_image_erase_eq Ev v (fun f hf => (Finset.mem_filter.mp hf).2)
  · intro p hp
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hp
    simp only [Ev, Finset.mem_filter] at hf
    rw [Finset.card_erase_of_mem hf.2, h3 f hf.1]
  · intro x
    by_cases hxv : x = v
    · subst hxv
      have hemp : G.filter (fun p => x ∈ p) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro p hp
        obtain ⟨f, _, rfl⟩ := Finset.mem_image.mp hp
        simp
      rw [hemp]; simp
    · have hsub : (G.filter (fun p => x ∈ p)).image (fun p => insert v p) ⊆
          edges.filter (fun f => v ∈ f ∧ x ∈ f) := by
        intro f hf
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hf
        simp only [Finset.mem_filter] at hp
        obtain ⟨hpG, hxp⟩ := hp
        obtain ⟨g, hgEv, rfl⟩ := Finset.mem_image.mp hpG
        simp only [Ev, Finset.mem_filter] at hgEv
        rw [Finset.insert_erase hgEv.2]
        exact Finset.mem_filter.mpr ⟨hgEv.1, hgEv.2, Finset.mem_of_mem_erase hxp⟩
      have hinj : Set.InjOn (fun p : Finset (Fin n) => insert v p)
          (G.filter (fun p => x ∈ p)) := by
        intro p₁ hp₁ p₂ hp₂ heq
        have hv1 : v ∉ p₁ := by
          obtain ⟨g, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hp₁).1
          simp
        have hv2 : v ∉ p₂ := by
          obtain ⟨g, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hp₂).1
          simp
        have h1 := Finset.erase_insert hv1
        have h2 := Finset.erase_insert hv2
        dsimp only at heq
        rw [← h1, ← h2, heq]
      calc
        (G.filter (fun p => x ∈ p)).card
            = ((G.filter (fun p => x ∈ p)).image (fun p => insert v p)).card :=
              (Finset.card_image_of_injOn hinj).symm
        _ ≤ (edges.filter (fun f => v ∈ f ∧ x ∈ f)).card := Finset.card_le_card hsub
        _ ≤ 2 := hcodeg2 v x (Ne.symm hxv)
  · intro e he p hp
    simp only [Finset.mem_filter] at he
    obtain ⟨he_ed, hve⟩ := he
    obtain ⟨f, hfEv, rfl⟩ := Finset.mem_image.mp hp
    simp only [Ev, Finset.mem_filter] at hfEv
    obtain ⟨w, hwe, hwf⟩ := Finset.not_disjoint_iff.mp (hinter e he_ed f hfEv.1)
    have hwv : w ≠ v := fun h => hve (h ▸ hwe)
    exact Finset.not_disjoint_iff.mpr ⟨w, hwe, Finset.mem_erase.mpr ⟨hwv, hwf⟩⟩

private lemma case_deg_five {n : ℕ} (edges : Finset (Finset (Fin n)))
    (h3 : ∀ e ∈ edges, e.card = 3)
    (hinter : ∀ e ∈ edges, ∀ f ∈ edges, ¬ Disjoint e f)
    (hcodeg2 : ∀ u v : Fin n, u ≠ v → (edges.filter (fun f => u ∈ f ∧ v ∈ f)).card ≤ 2)
    (v : Fin n) (hdeg5 : (edges.filter (fun f => v ∈ f)).card = 5) :
    edges.card ≤ 10 := by
  obtain ⟨hGcard, hG2, hGdeg, hEn_cov⟩ := link_graph_props edges h3 hinter hcodeg2 v
  set Ev := edges.filter (fun f => v ∈ f)
  set En := edges.filter (fun f => v ∉ f)
  set G := Ev.image (fun f => f.erase v)
  have hEn_card : En.card ≤ 5 :=
    covers3_card_le_five G hG2 (by rw [hGcard, hdeg5]) hGdeg En
      (fun e he => h3 e (Finset.mem_filter.mp he).1) hEn_cov
  have hpart := card_filter_add_card_filter_not edges (fun f => v ∈ f)
  change Ev.card + En.card = edges.card at hpart
  omega

private lemma case_deg_six_false {n : ℕ} (edges : Finset (Finset (Fin n)))
    (h3 : ∀ e ∈ edges, e.card = 3)
    (hinter : ∀ e ∈ edges, ∀ f ∈ edges, ¬ Disjoint e f)
    (havoid : ∀ deleted : Finset (Fin n), deleted.card ≤ 2 → ∃ e ∈ edges, Disjoint e deleted)
    (hcodeg2 : ∀ u v : Fin n, u ≠ v → (edges.filter (fun f => u ∈ f ∧ v ∈ f)).card ≤ 2)
    (v : Fin n) (hdeg6 : (edges.filter (fun f => v ∈ f)).card = 6) :
    False := by
  obtain ⟨hGcard, hG2, hGdeg, hEn_cov⟩ := link_graph_props edges h3 hinter hcodeg2 v
  set Ev := edges.filter (fun f => v ∈ f)
  set En := edges.filter (fun f => v ∉ f)
  set G := Ev.image (fun f => f.erase v)
  have hG6 : G.card = 6 := by rw [hGcard, hdeg6]
  have cover_props : ∀ e ∈ En,
      (∀ x ∈ e, (G.filter (fun p => x ∈ p)).card = 2) ∧
      (∀ p ∈ G, ¬ p ⊆ e) := by
    intro e he
    have he3 : e.card = 3 := h3 e (Finset.mem_filter.mp he).1
    have hsum_eq := sum_filter_card_eq_sum_inter_card G e
    have hL_le : ∑ x ∈ e, (G.filter (fun p => x ∈ p)).card ≤ 6 := by
      calc
        ∑ x ∈ e, (G.filter (fun p => x ∈ p)).card ≤ ∑ _x ∈ e, 2 :=
          Finset.sum_le_sum (fun x _ => hGdeg x)
        _ = 6 := by simp [he3]
    have hR_ge : 6 ≤ ∑ p ∈ G, (e ∩ p).card := by
      calc
        6 = ∑ _p ∈ G, 1 := by simp [hG6]
        _ ≤ ∑ p ∈ G, (e ∩ p).card := by
          apply Finset.sum_le_sum
          intro p hp
          obtain ⟨x, hxe, hxp⟩ := Finset.not_disjoint_iff.mp (hEn_cov e he p hp)
          exact Finset.card_pos.mpr ⟨x, Finset.mem_inter.mpr ⟨hxe, hxp⟩⟩
    have hL_eq : ∑ x ∈ e, (G.filter (fun p => x ∈ p)).card = 6 := by omega
    have hR_eq : ∑ p ∈ G, (e ∩ p).card = 6 := by omega
    constructor
    · intro x hxe
      by_contra hne
      have hlt : (G.filter (fun p => x ∈ p)).card < 2 := by
        have := hGdeg x; omega
      have hstrict : ∑ y ∈ e, (G.filter (fun p => y ∈ p)).card < ∑ _y ∈ e, 2 :=
        Finset.sum_lt_sum (fun y _ => hGdeg y) ⟨x, hxe, hlt⟩
      simp only [Finset.sum_const, smul_eq_mul, he3] at hstrict
      omega
    · intro p hp hsub
      have hinter_card : (e ∩ p).card = 2 := by
        rw [Finset.inter_eq_right.mpr hsub, hG2 p hp]
      have hstrict : ∑ _q ∈ G, 1 < ∑ q ∈ G, (e ∩ q).card := by
        apply Finset.sum_lt_sum
        · intro q hq
          obtain ⟨x, hxe, hxq⟩ := Finset.not_disjoint_iff.mp (hEn_cov e he q hq)
          exact Finset.card_pos.mpr ⟨x, Finset.mem_inter.mpr ⟨hxe, hxq⟩⟩
        · exact ⟨p, hp, by omega⟩
      simp only [Finset.sum_const, smul_eq_mul, mul_one, hG6] at hstrict
      omega
  obtain ⟨e, he_ed, he_disj⟩ := havoid {v} (by simp)
  have hve : v ∉ e := fun h => Finset.disjoint_left.mp he_disj h (Finset.mem_singleton_self v)
  have heEn : e ∈ En := Finset.mem_filter.mpr ⟨he_ed, hve⟩
  obtain ⟨a, hae⟩ := Finset.card_pos.mp (by rw [h3 e he_ed]; omega : 0 < e.card)
  have hdel_va : ({v, a} : Finset (Fin n)).card ≤ 2 := by
    calc ({v, a} : Finset (Fin n)).card ≤ ({a} : Finset (Fin n)).card + 1 := Finset.card_insert_le _ _
      _ = 2 := by simp
  obtain ⟨e', he'_ed, he'_disj⟩ := havoid {v, a} hdel_va
  have hve' : v ∉ e' := fun h => Finset.disjoint_left.mp he'_disj h (by simp)
  have hae' : a ∉ e' := fun h => Finset.disjoint_left.mp he'_disj h (by simp)
  have he'En : e' ∈ En := Finset.mem_filter.mpr ⟨he'_ed, hve'⟩
  obtain ⟨a', ha'e, ha'e'⟩ := Finset.not_disjoint_iff.mp (hinter e he_ed e' he'_ed)
  have ha_deg : (G.filter (fun p => a ∈ p)).card = 2 := (cover_props e heEn).1 a hae
  obtain ⟨p₁, p₂, hp12, hGa_eq⟩ := Finset.card_eq_two.mp ha_deg
  have hp₁G : p₁ ∈ G := (Finset.mem_filter.mp (by rw [hGa_eq]; simp : p₁ ∈ _)).1
  have ha_p₁ : a ∈ p₁ := (Finset.mem_filter.mp (by rw [hGa_eq]; simp : p₁ ∈ _)).2
  have hp₂G : p₂ ∈ G := (Finset.mem_filter.mp (by rw [hGa_eq]; simp : p₂ ∈ _)).1
  have ha_p₂ : a ∈ p₂ := (Finset.mem_filter.mp (by rw [hGa_eq]; simp : p₂ ∈ _)).2
  obtain ⟨b₁, hb1a, hp₁_eq⟩ := exists_other_of_card_two (hG2 p₁ hp₁G) ha_p₁
  obtain ⟨b₂, hb2a, hp₂_eq⟩ := exists_other_of_card_two (hG2 p₂ hp₂G) ha_p₂
  have hb12 : b₁ ≠ b₂ := fun h => hp12 (by rw [hp₁_eq, hp₂_eq, h])
  have hb₁_not_e : b₁ ∉ e := by
    intro hb₁e
    apply (cover_props e heEn).2 p₁ hp₁G
    rw [hp₁_eq]
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have hb₂_not_e : b₂ ∉ e := by
    intro hb₂e
    apply (cover_props e heEn).2 p₂ hp₂G
    rw [hp₂_eq]
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have hb₁_e' : b₁ ∈ e' := by
    obtain ⟨w, hwe', hwp⟩ := Finset.not_disjoint_iff.mp (hEn_cov e' he'En p₁ hp₁G)
    rw [hp₁_eq] at hwp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hwp
    rcases hwp with rfl | rfl
    · exact absurd hwe' hae'
    · exact hwe'
  have hb₂_e' : b₂ ∈ e' := by
    obtain ⟨w, hwe', hwp⟩ := Finset.not_disjoint_iff.mp (hEn_cov e' he'En p₂ hp₂G)
    rw [hp₂_eq] at hwp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hwp
    rcases hwp with rfl | rfl
    · exact absurd hwe' hae'
    · exact hwe'
  have ha'b1 : a' ≠ b₁ := fun h => hb₁_not_e (h ▸ ha'e)
  have ha'b2 : a' ≠ b₂ := fun h => hb₂_not_e (h ▸ ha'e)
  have he'_eq : e' = {a', b₁, b₂} :=
    eq_triple_of_card_three (h3 e' he'_ed) ha'e' hb₁_e' hb₂_e' ha'b1 ha'b2 hb12
  have ha'_deg : (G.filter (fun p => a' ∈ p)).card = 2 := (cover_props e heEn).1 a' ha'e
  obtain ⟨q, hq_mem⟩ := Finset.card_pos.mp (by omega : 0 < (G.filter (fun p => a' ∈ p)).card)
  have hqG : q ∈ G := (Finset.mem_filter.mp hq_mem).1
  have ha'_q : a' ∈ q := (Finset.mem_filter.mp hq_mem).2
  obtain ⟨c, hca', hq_eq⟩ := exists_other_of_card_two (hG2 q hqG) ha'_q
  have hc_not_e : c ∉ e := by
    intro hce
    apply (cover_props e heEn).2 q hqG
    rw [hq_eq]
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have hc_not_e' : c ∉ e' := by
    intro hce'
    apply (cover_props e' he'En).2 q hqG
    rw [hq_eq]
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have hGc_eq : G.filter (fun r => c ∈ r) = {q} := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨hrG, hcr⟩
      obtain ⟨w, hwc, hr_eq⟩ := exists_other_of_card_two (hG2 r hrG) hcr
      have hwe : w ∈ e := by
        obtain ⟨u, hue, hur⟩ := Finset.not_disjoint_iff.mp (hEn_cov e heEn r hrG)
        rw [hr_eq] at hur
        simp only [Finset.mem_insert, Finset.mem_singleton] at hur
        rcases hur with rfl | rfl
        · exact absurd hue hc_not_e
        · exact hue
      have hwe' : w ∈ e' := by
        obtain ⟨u, hue', hur⟩ := Finset.not_disjoint_iff.mp (hEn_cov e' he'En r hrG)
        rw [hr_eq] at hur
        simp only [Finset.mem_insert, Finset.mem_singleton] at hur
        rcases hur with rfl | rfl
        · exact absurd hue' hc_not_e'
        · exact hue'
      rw [he'_eq] at hwe'
      simp only [Finset.mem_insert, Finset.mem_singleton] at hwe'
      have hwa' : w = a' := by
        rcases hwe' with rfl | rfl | rfl
        · rfl
        · exact absurd hwe hb₁_not_e
        · exact absurd hwe hb₂_not_e
      rw [hr_eq, hq_eq, hwa', Finset.pair_comm]
    · rintro rfl
      exact ⟨hqG, by rw [hq_eq]; simp⟩
  have hc_deg1 : (G.filter (fun r => c ∈ r)).card = 1 := by rw [hGc_eq]; simp
  have hdel_va' : ({v, a'} : Finset (Fin n)).card ≤ 2 := by
    calc ({v, a'} : Finset (Fin n)).card ≤ ({a'} : Finset (Fin n)).card + 1 := Finset.card_insert_le _ _
      _ = 2 := by simp
  obtain ⟨e'', he''_ed, he''_disj⟩ := havoid {v, a'} hdel_va'
  have hve'' : v ∉ e'' := fun h => Finset.disjoint_left.mp he''_disj h (by simp)
  have ha'e'' : a' ∉ e'' := fun h => Finset.disjoint_left.mp he''_disj h (by simp)
  have he''En : e'' ∈ En := Finset.mem_filter.mpr ⟨he''_ed, hve''⟩
  have hce'' : c ∈ e'' := by
    obtain ⟨w, hwe'', hwq⟩ := Finset.not_disjoint_iff.mp (hEn_cov e'' he''En q hqG)
    rw [hq_eq] at hwq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hwq
    rcases hwq with rfl | rfl
    · exact absurd hwe'' ha'e''
    · exact hwe''
  have hc_deg2 : (G.filter (fun r => c ∈ r)).card = 2 := (cover_props e'' he''En).1 c hce''
  omega

end OMA.P_arxiv_2503_08406_R2_H1

theorem OMA.solution : OMA.R_arxiv_2503_08406_R2.H1 := by
  intro n edges h3 hinter havoid
  by_cases h3c : ∃ u v : Fin n, u ≠ v ∧ (edges.filter (fun f => u ∈ f ∧ v ∈ f)).card = 3
  · obtain ⟨u, v, huv, hcodeg⟩ := h3c
    exact OMA.P_arxiv_2503_08406_R2_H1.case_codeg_three edges h3 hinter havoid u v huv hcodeg
  · have hcodeg2 : ∀ u v : Fin n, u ≠ v → (edges.filter (fun f => u ∈ f ∧ v ∈ f)).card ≤ 2 := by
      intro u v huv
      have hle := OMA.P_arxiv_2503_08406_R2_H1.codeg_le_three edges h3 hinter havoid u v huv
      have hne : (edges.filter (fun f => u ∈ f ∧ v ∈ f)).card ≠ 3 :=
        fun heq => h3c ⟨u, v, huv, heq⟩
      omega
    by_cases h6 : ∃ v : Fin n, (edges.filter (fun f => v ∈ f)).card = 6
    · obtain ⟨v, hv6⟩ := h6
      exact False.elim
        (OMA.P_arxiv_2503_08406_R2_H1.case_deg_six_false edges h3 hinter havoid hcodeg2 v hv6)
    · by_cases h5 : ∃ v : Fin n, (edges.filter (fun f => v ∈ f)).card = 5
      · obtain ⟨v, hv5⟩ := h5
        exact OMA.P_arxiv_2503_08406_R2_H1.case_deg_five edges h3 hinter hcodeg2 v hv5
      · have hdeg4 : ∀ v : Fin n, (edges.filter (fun f => v ∈ f)).card ≤ 4 := by
          intro v
          have hle := OMA.P_arxiv_2503_08406_R2_H1.deg_le_six edges h3 hinter havoid hcodeg2 v
          have hne6 : (edges.filter (fun f => v ∈ f)).card ≠ 6 := fun heq => h6 ⟨v, heq⟩
          have hne5 : (edges.filter (fun f => v ∈ f)).card ≠ 5 := fun heq => h5 ⟨v, heq⟩
          omega
        exact OMA.P_arxiv_2503_08406_R2_H1.case_max_deg_le_four edges h3 hinter havoid hdeg4
