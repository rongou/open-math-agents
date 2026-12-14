import OMAReductions.R_arxiv_1809_08324_R3
import Mathlib

-- Step arxiv-1809.08324.R3.H1: hypothesis H1 of reduction arxiv-1809.08324.R3
-- Credit: @MatEE404
-- H1: the cases k = 1 and k = 2 of Conjecture 1.5 of Seymour and Spirkl (arXiv 1809.08324).
-- k = 1: double counting of the arcs A to B and B to A.
-- k = 2: the counting proof of their Theorem 1.6 (section 5): choose v in B with weight
-- proportional to its in-degree; then the in-neighbours of v, the vertices at distance 3 to v
-- and the out-neighbours of v are disjoint subsets of A, and Cauchy-Schwarz bounds their sizes.

namespace OMA.P3SeymourSpirkl

open Finset

theorem core {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (r : A → B → Prop) (s : B → A → Prop) [∀ a, DecidablePred (r a)]
    [∀ b, DecidablePred (s b)]
    (b a : ℕ) (hb : ∀ u, (univ.filter (r u)).card = b)
    (ha : ∀ v, a ≤ (univ.filter (s v)).card)
    (h2 : ∀ u v, r u v → ¬ s v u)
    (h4 : ∀ u x y v, r u x → s x y → r y v → ¬ s v u) :
    (Fintype.card A * b) ^ 2 + 2 * Fintype.card B * (Fintype.card A * a * b) ≤
      Fintype.card B * (Fintype.card A * (Fintype.card A * b)) := by
  classical
  -- in-degree of v
  set d : B → ℕ := fun v => (univ.filter (fun u => r u v)).card with hd
  set N2 : A → Finset A := fun u => univ.filter (fun y => ∃ x, r u x ∧ s x y) with hN2
  set N3 : A → Finset B := fun u => univ.filter (fun v => (∃ y ∈ N2 u, r y v) ∧ ¬ r u v)
    with hN3
  set M3 : B → Finset A := fun v => univ.filter (fun u => v ∈ N3 u) with hM3
  have hrow : ∀ u, ∑ v, (if r u v then 1 else 0) = b := by
    intro u; rw [← hb u, card_filter]
  have F1 : ∑ v, d v = Fintype.card A * b := by
    simp only [hd, card_filter]
    rw [sum_comm]
    simp only [hrow, sum_const, card_univ, smul_eq_mul]
  have CS : (∑ v, d v) ^ 2 ≤ Fintype.card B * ∑ v, d v ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := (univ : Finset B)) (f := d)
    simpa [card_univ] using this
  -- the key count: for every u, the vertices at distance 3 from u receive many arcs
  have F3 : ∀ u, a * b ≤ ∑ v ∈ N3 u, d v := by
    intro u
    set Ru := univ.filter (r u) with hRu
    have hRuc : Ru.card = b := hb u
    have hS : ∀ x ∈ Ru, univ.filter (s x) ⊆ N2 u := by
      intro x hx y hy
      simp only [hRu, mem_filter, mem_univ, true_and] at hx hy
      simp only [hN2, mem_filter, mem_univ, true_and]
      exact ⟨x, hx, hy⟩
    have P12 : ∑ y ∈ N2 u, ∑ x ∈ Ru, ((if r y x then 1 else 0) + (if s x y then 1 else 0))
        ≤ (N2 u).card * b := by
      calc ∑ y ∈ N2 u, ∑ x ∈ Ru, ((if r y x then 1 else 0) + (if s x y then 1 else 0))
          ≤ ∑ y ∈ N2 u, ∑ x ∈ Ru, (1 : ℕ) := by
            apply sum_le_sum; intro y _; apply sum_le_sum; intro x _
            by_cases h1 : r y x
            · have h1' : ¬ s x y := h2 y x h1
              simp [h1, h1']
            · by_cases h3 : s x y <;> simp [h1, h3]
        _ = (N2 u).card * b := by simp [hRuc]
    have P2 : b * a ≤ ∑ y ∈ N2 u, ∑ x ∈ Ru, (if s x y then 1 else 0) := by
      rw [sum_comm]
      calc b * a = ∑ _x ∈ Ru, a := by simp [hRuc]
        _ ≤ ∑ x ∈ Ru, ∑ y ∈ N2 u, (if s x y then 1 else 0) := by
          apply sum_le_sum; intro x hx
          rw [← card_filter]
          calc a ≤ (univ.filter (s x)).card := ha x
            _ = ((N2 u).filter (s x)).card := by
              congr 1
              ext y
              simp only [mem_filter, mem_univ, true_and]
              constructor
              · intro hy; exact ⟨hS x hx (by simpa using hy), hy⟩
              · intro hy; exact hy.2
    have PQ : (N2 u).card * b ≤ ∑ y ∈ N2 u, ∑ x ∈ Ru, (if r y x then 1 else 0)
        + ∑ y ∈ N2 u, ∑ v ∈ N3 u, (if r y v then 1 else 0) := by
      rw [← sum_add_distrib]
      calc (N2 u).card * b = ∑ _y ∈ N2 u, b := by simp
        _ ≤ _ := by
          apply sum_le_sum; intro y hy
          rw [← card_filter, ← card_filter, ← hb y]
          calc (univ.filter (r y)).card ≤ (Ru.filter (r y) ∪ (N3 u).filter (r y)).card := by
                apply card_le_card
                intro v hv
                simp only [mem_filter, mem_univ, true_and] at hv
                simp only [mem_union, mem_filter]
                by_cases huv : r u v
                · left; exact ⟨by simpa [hRu] using huv, hv⟩
                · right
                  refine ⟨?_, hv⟩
                  simp only [hN3, mem_filter, mem_univ, true_and]
                  exact ⟨⟨y, hy, hv⟩, huv⟩
            _ ≤ _ := card_union_le _ _
    have hsplit := sum_add_distrib (s := N2 u)
      (f := fun y => ∑ x ∈ Ru, (if r y x then 1 else 0))
      (g := fun y => ∑ x ∈ Ru, (if s x y then 1 else 0))
    have hP12 : ∑ y ∈ N2 u, ∑ x ∈ Ru, (if r y x then 1 else 0)
        + ∑ y ∈ N2 u, ∑ x ∈ Ru, (if s x y then 1 else 0) ≤ (N2 u).card * b := by
      rw [← hsplit]
      simpa only [← sum_add_distrib] using P12
    have hQ : a * b ≤ ∑ y ∈ N2 u, ∑ v ∈ N3 u, (if r y v then 1 else 0) := by
      have : a * b = b * a := Nat.mul_comm a b
      omega
    calc a * b ≤ ∑ y ∈ N2 u, ∑ v ∈ N3 u, (if r y v then 1 else 0) := hQ
      _ = ∑ v ∈ N3 u, ((N2 u).filter (fun y => r y v)).card := by
        rw [sum_comm]; simp only [card_filter]
      _ ≤ ∑ v ∈ N3 u, d v := by
        apply sum_le_sum; intro v _
        apply card_le_card
        intro y hy
        simp only [mem_filter, mem_univ, true_and] at hy ⊢
        exact hy.2
  have F4 : Fintype.card A * (a * b) ≤ ∑ v, d v * (M3 v).card := by
    calc Fintype.card A * (a * b) = ∑ _u : A, a * b := by simp
      _ ≤ ∑ u, ∑ v ∈ N3 u, d v := sum_le_sum fun u _ => F3 u
      _ = ∑ u, ∑ v, (if v ∈ N3 u then d v else 0) := by
        apply sum_congr rfl; intro u _
        rw [← sum_filter]; congr 1; ext v; simp
      _ = ∑ v, ∑ u, (if v ∈ N3 u then d v else 0) := sum_comm
      _ = ∑ v, d v * (M3 v).card := by
        apply sum_congr rfl; intro v _
        rw [hM3, card_filter, mul_sum]
        apply sum_congr rfl; intro u _
        split_ifs <;> simp
  have F5 : ∀ v, d v + (M3 v).card + (univ.filter (s v)).card ≤ Fintype.card A := by
    intro v
    have hd1 : Disjoint (univ.filter (fun u => r u v)) (M3 v) := by
      rw [disjoint_left]
      intro u hu hu3
      simp only [hM3, hN3, mem_filter, mem_univ, true_and] at hu hu3
      exact hu3.2 hu
    have hd2 : Disjoint (univ.filter (fun u => r u v) ∪ M3 v) (univ.filter (s v)) := by
      rw [disjoint_left]
      intro u hu hus
      simp only [mem_filter, mem_univ, true_and] at hus
      rcases mem_union.mp hu with hu | hu
      · simp only [mem_filter, mem_univ, true_and] at hu
        exact h2 u v hu hus
      · simp only [hM3, hN3, hN2, mem_filter, mem_univ, true_and] at hu
        obtain ⟨⟨y, ⟨x, hux, hxy⟩, hyv⟩, -⟩ := hu
        exact h4 u x y v hux hxy hyv hus
    have := card_le_univ (univ.filter (fun u => r u v) ∪ M3 v ∪ univ.filter (s v))
    rw [card_union_of_disjoint hd2, card_union_of_disjoint hd1] at this
    simpa [hd] using this
  have F6 : ∑ v, d v ^ 2 + Fintype.card A * (a * b) + a * (Fintype.card A * b) ≤
      Fintype.card A * (Fintype.card A * b) := by
    have hS6 : a * (Fintype.card A * b) ≤ ∑ v, d v * (univ.filter (s v)).card := by
      rw [← F1, mul_sum]
      apply sum_le_sum; intro v _
      rw [Nat.mul_comm]
      exact Nat.mul_le_mul_left _ (ha v)
    calc ∑ v, d v ^ 2 + Fintype.card A * (a * b) + a * (Fintype.card A * b)
        ≤ ∑ v, d v ^ 2 + ∑ v, d v * (M3 v).card + ∑ v, d v * (univ.filter (s v)).card := by
          omega
      _ = ∑ v, d v * (d v + (M3 v).card + (univ.filter (s v)).card) := by
          rw [← sum_add_distrib, ← sum_add_distrib]
          apply sum_congr rfl; intro v _; ring
      _ ≤ ∑ v, d v * Fintype.card A := sum_le_sum fun v _ => Nat.mul_le_mul_left _ (F5 v)
      _ = Fintype.card A * (Fintype.card A * b) := by rw [← sum_mul, F1]; ring
  rw [F1] at CS
  have F7 := Nat.mul_le_mul_left (Fintype.card B) F6
  nlinarith [F7, CS]

end OMA.P3SeymourSpirkl

open Finset in
theorem OMA.solution : OMA.R_arxiv_1809_08324_R3.H1 := by
  intro k hk1 hk2 α β hα hβ hsum A B _ _ _ _ r s _ _ hr hs
  classical
  by_contra hno
  have h2 : ∀ u v, r u v → ¬ s v u := by
    intro u v huv hvu
    refine hno ⟨1, le_refl 1, hk1, fun _ => u, fun _ => v, rfl, fun i hi => ?_⟩
    exact ⟨huv, hvu⟩
  have hA : (0 : ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
  have hB : (0 : ℝ) < Fintype.card B := by exact_mod_cast Fintype.card_pos
  rcases (show k = 1 ∨ k = 2 by omega) with rfl | rfl
  · -- k = 1: double counting
    have hT : ∀ u, (univ.filter (r u)).card + (univ.filter (fun v => s v u)).card
        ≤ Fintype.card B := by
      intro u
      have hdis : Disjoint (univ.filter (r u)) (univ.filter (fun v => s v u)) := by
        rw [disjoint_left]
        intro v hv hv'
        simp only [mem_filter, mem_univ, true_and] at hv hv'
        exact h2 u v hv hv'
      rw [← card_union_of_disjoint hdis]
      exact card_le_univ _
    have hsumT : ∑ u, (univ.filter (fun v => s v u)).card
        = ∑ v, (univ.filter (s v)).card := by
      simp only [card_filter]
      exact sum_comm
    have hnat : ∑ u, (univ.filter (r u)).card + ∑ v, (univ.filter (s v)).card
        ≤ Fintype.card A * Fintype.card B := by
      rw [← hsumT, ← sum_add_distrib]
      calc ∑ u, ((univ.filter (r u)).card + (univ.filter (fun v => s v u)).card)
          ≤ ∑ _u : A, Fintype.card B := sum_le_sum fun u _ => hT u
        _ = Fintype.card A * Fintype.card B := by simp
    have hreal : (∑ u, ((univ.filter (r u)).card : ℝ)) + ∑ v, ((univ.filter (s v)).card : ℝ)
        ≤ (Fintype.card A : ℝ) * Fintype.card B := by exact_mod_cast hnat
    have hR : (Fintype.card A : ℝ) * (β * Fintype.card B) ≤ ∑ u, ((univ.filter (r u)).card : ℝ) := by
      calc (Fintype.card A : ℝ) * (β * Fintype.card B) = ∑ _u : A, β * (Fintype.card B : ℝ) := by
            simp
        _ ≤ _ := sum_le_sum fun u _ => hr u
    have hS : (Fintype.card B : ℝ) * (α * Fintype.card A) ≤ ∑ v, ((univ.filter (s v)).card : ℝ) := by
      calc (Fintype.card B : ℝ) * (α * Fintype.card A) = ∑ _v : B, α * (Fintype.card A : ℝ) := by
            simp
        _ ≤ _ := sum_le_sum fun v _ => hs v
    have hsum' : 1 < α + β := by simpa using hsum
    nlinarith [mul_pos hA hB]
  · -- k = 2
    have h4 : ∀ u x y v, r u x → s x y → r y v → ¬ s v u := by
      intro u x y v hux hxy hyv hvu
      refine hno ⟨2, by norm_num, le_refl 2, fun i => if i = 1 then y else u,
        fun i => if i = 0 then x else v, by simp, fun i hi => ?_⟩
      interval_cases i
      · simp [hux, hxy]
      · simp [hyv, hvu]
    obtain ⟨u0, -, hu0⟩ := exists_min_image univ (fun u => (univ.filter (r u)).card)
      univ_nonempty
    obtain ⟨v0, -, hv0⟩ := exists_min_image univ (fun v => (univ.filter (s v)).card)
      univ_nonempty
    set b := (univ.filter (r u0)).card with hbdef
    set a := (univ.filter (s v0)).card with hadef
    choose T hTsub hTcard using fun u => exists_subset_card_eq (hu0 u (mem_univ u))
    let r' : A → B → Prop := fun u v => v ∈ T u
    have hr'r : ∀ u v, r' u v → r u v := by
      intro u v h
      have := hTsub u h
      simpa using this
    have hb' : ∀ u, (univ.filter (r' u)).card = b := by
      intro u
      have : univ.filter (r' u) = T u := by ext v; simp [r']
      rw [this, hTcard u]
    have key := OMA.P3SeymourSpirkl.core r' s b a hb' (fun v => hv0 v (mem_univ v))
      (fun u v h => h2 u v (hr'r u v h))
      (fun u x y v h1 h3 h5 => h4 u x y v (hr'r u x h1) h3 (hr'r y v h5))
    have hbr : β * Fintype.card B ≤ (b : ℝ) := hr u0
    have har : α * Fintype.card A ≤ (a : ℝ) := hs v0
    have hbpos : 0 < b := by
      have : (0 : ℝ) < b := lt_of_lt_of_le (mul_pos hβ hB) hbr
      exact_mod_cast this
    have hApos : 0 < Fintype.card A := Fintype.card_pos
    have hdiv : Fintype.card A * b + 2 * Fintype.card B * a
        ≤ Fintype.card B * Fintype.card A := by
      apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos hApos hbpos)
      calc Fintype.card A * b * (Fintype.card A * b + 2 * Fintype.card B * a)
          = (Fintype.card A * b) ^ 2 + 2 * Fintype.card B * (Fintype.card A * a * b) := by ring
        _ ≤ _ := key
        _ = Fintype.card A * b * (Fintype.card B * Fintype.card A) := by ring
    have hdivR : (Fintype.card A : ℝ) * b + 2 * Fintype.card B * a
        ≤ Fintype.card B * Fintype.card A := by exact_mod_cast hdiv
    have hsum' : 1 < 2 * α + β := by simpa using hsum
    have e1 : (Fintype.card A : ℝ) * (β * Fintype.card B) ≤ Fintype.card A * b :=
      mul_le_mul_of_nonneg_left hbr hA.le
    have e2 : (Fintype.card B : ℝ) * (α * Fintype.card A) ≤ Fintype.card B * a :=
      mul_le_mul_of_nonneg_left har hB.le
    nlinarith [mul_pos hA hB]
