-- Upstream: statements/mo-384331.lean (declaration OMA.S_mo_384331.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_384331
import Mathlib

open OMA.S_mo_384331

theorem OMA.solution : type_of% @OMA.S_mo_384331.main := by
  intro n
  have hdeg : ∀ S : Vertex n, (johnsonGraph n).degree S = 2 * (n - 2) := by
    intro S
    have hP : (S.1 ×ˢ S.1ᶜ).card = 2 * (n - 2) := by
      simp [Finset.card_product, Finset.card_compl, S.2]
    have hmk : ∀ p ∈ S.1 ×ˢ S.1ᶜ, ({p.1, p.2} : Finset (Fin n)).card = 2 := by
      intro p hp
      obtain ⟨h1, h2⟩ := Finset.mem_product.1 hp
      rw [Finset.card_pair]
      intro h
      exact (Finset.mem_compl.1 h2) (by rw [← h]; exact h1)
    have hinter : ∀ p ∈ S.1 ×ˢ S.1ᶜ, S.1 ∩ ({p.1, p.2} : Finset (Fin n)) = {p.1} := by
      intro p hp
      obtain ⟨h1, h2⟩ := Finset.mem_product.1 hp
      have h2' := Finset.mem_compl.1 h2
      ext x
      simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hx, rfl | rfl⟩
        · rfl
        · exact absurd hx h2'
      · rintro rfl
        exact ⟨h1, Or.inl rfl⟩
    rw [← hP, ← SimpleGraph.card_neighborFinset_eq_degree]
    symm
    refine Finset.card_bij (fun p hp => (⟨{p.1, p.2}, hmk p hp⟩ : Vertex n)) ?_ ?_ ?_
    · intro p hp
      rw [SimpleGraph.mem_neighborFinset]
      show (S.1 ∩ ({p.1, p.2} : Finset (Fin n))).card = 1
      rw [hinter p hp]
      simp
    · intro p hp q hq h
      have h' : ({p.1, p.2} : Finset (Fin n)) = {q.1, q.2} := congrArg Subtype.val h
      obtain ⟨hp1, hp2⟩ := Finset.mem_product.1 hp
      obtain ⟨hq1, hq2⟩ := Finset.mem_product.1 hq
      have hp2' := Finset.mem_compl.1 hp2
      have hq2' := Finset.mem_compl.1 hq2
      have e1 : p.1 ∈ ({q.1, q.2} : Finset (Fin n)) := by rw [← h']; simp
      have e2 : p.2 ∈ ({q.1, q.2} : Finset (Fin n)) := by rw [← h']; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at e1 e2
      have a1 : p.1 = q.1 := by
        rcases e1 with e | e
        · exact e
        · exact absurd (e ▸ hp1) hq2'
      have a2 : p.2 = q.2 := by
        rcases e2 with e | e
        · exact absurd (e ▸ hq1) hp2'
        · exact e
      exact Prod.ext a1 a2
    · intro T hT
      rw [SimpleGraph.mem_neighborFinset] at hT
      change (S.1 ∩ T.1).card = 1 at hT
      obtain ⟨a, ha⟩ := Finset.card_eq_one.1 hT
      have haI : a ∈ S.1 ∩ T.1 := by rw [ha]; simp
      obtain ⟨haS, haT⟩ := Finset.mem_inter.1 haI
      obtain ⟨x, y, hxy, hT2⟩ := Finset.card_eq_two.1 T.2
      have hay : a ∈ ({x, y} : Finset (Fin n)) := by rw [← hT2]; exact haT
      simp only [Finset.mem_insert, Finset.mem_singleton] at hay
      rcases hay with rfl | rfl
      · have hy : y ∉ S.1 := by
          intro hy
          have : y ∈ S.1 ∩ T.1 := Finset.mem_inter.2 ⟨hy, by rw [hT2]; simp⟩
          rw [ha] at this
          exact hxy (Finset.mem_singleton.1 this).symm
        refine ⟨(a, y), Finset.mem_product.2 ⟨haS, Finset.mem_compl.2 hy⟩, Subtype.ext ?_⟩
        exact hT2.symm
      · have hy : x ∉ S.1 := by
          intro hy
          have : x ∈ S.1 ∩ T.1 := Finset.mem_inter.2 ⟨hy, by rw [hT2]; simp⟩
          rw [ha] at this
          exact hxy (by simpa using this)
        refine ⟨(a, x), Finset.mem_product.2 ⟨haS, Finset.mem_compl.2 hy⟩, Subtype.ext ?_⟩
        show ({a, x} : Finset (Fin n)) = T.1
        rw [hT2, Finset.pair_comm]
  refine ⟨?_, hdeg, ?_⟩
  · simpa using Fintype.card_finset_len (α := Fin n) 2
  · intro hn S T hne
    by_cases hadj : (johnsonGraph n).Adj S T
    · exact ⟨SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil, by simp⟩
    · obtain ⟨a, b, hab, hS⟩ := Finset.card_eq_two.1 S.2
      obtain ⟨c, d, hcd, hT⟩ := Finset.card_eq_two.1 T.2
      have hadj' : ¬ (S.1 ∩ T.1).card = 1 := hadj
      have hnotS : ∀ u v : Fin n, u ≠ v → S.1 = {u, v} → ∀ w ∈ T.1, w ≠ u → w ≠ v → True := by
        intros; trivial
      have hna : a ∉ T.1 := by
        intro haT
        by_cases hbT : b ∈ T.1
        · apply hne
          apply Subtype.ext
          apply Finset.eq_of_subset_of_card_le
          · intro w hw
            rw [hS] at hw
            simp only [Finset.mem_insert, Finset.mem_singleton] at hw
            rcases hw with rfl | rfl <;> assumption
          · rw [S.2, T.2]
        · apply hadj'
          rw [Finset.card_eq_one]
          refine ⟨a, ?_⟩
          ext x
          simp only [Finset.mem_inter, Finset.mem_singleton]
          constructor
          · rintro ⟨hx, hxT⟩
            rw [hS] at hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl
            · rfl
            · exact absurd hxT hbT
          · rintro rfl
            exact ⟨by rw [hS]; simp, haT⟩
      have hnb : b ∉ T.1 := by
        intro hbT
        apply hadj'
        rw [Finset.card_eq_one]
        refine ⟨b, ?_⟩
        ext x
        simp only [Finset.mem_inter, Finset.mem_singleton]
        constructor
        · rintro ⟨hx, hxT⟩
          rw [hS] at hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact absurd hxT hna
          · rfl
        · rintro rfl
          exact ⟨by rw [hS]; simp, hbT⟩
      have hcT : c ∈ T.1 := by rw [hT]; simp
      have hac : a ≠ c := fun h => hna (h ▸ hcT)
      let M : Vertex n := ⟨{a, c}, by rw [Finset.card_pair hac]⟩
      have h1 : johnsonGraph n |>.Adj S M := by
        show (S.1 ∩ ({a, c} : Finset (Fin n))).card = 1
        rw [Finset.card_eq_one]
        refine ⟨a, ?_⟩
        ext x
        simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hx, rfl | rfl⟩
          · rfl
          · exact absurd hcT (by rw [hS] at hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with h | h <;> [exact absurd (h ▸ hcT) hna; exact absurd (h ▸ hcT) hnb])
        · rintro rfl
          exact ⟨by rw [hS]; simp, Or.inl rfl⟩
      have h2 : johnsonGraph n |>.Adj M T := by
        show (({a, c} : Finset (Fin n)) ∩ T.1).card = 1
        rw [Finset.card_eq_one]
        refine ⟨c, ?_⟩
        ext x
        simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl, hxT⟩
          · exact absurd hxT hna
          · rfl
        · rintro rfl
          exact ⟨Or.inr rfl, hcT⟩
      exact ⟨SimpleGraph.Walk.cons h1 (SimpleGraph.Walk.cons h2 SimpleGraph.Walk.nil), by simp⟩
