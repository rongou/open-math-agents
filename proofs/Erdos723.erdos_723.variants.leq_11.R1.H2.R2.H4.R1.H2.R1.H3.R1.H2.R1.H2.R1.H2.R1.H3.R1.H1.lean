import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Sum

/-! The row joining interior points 1 and 18 has a third point in one of
three interchangeable singleton classes. Relabel that class and its fibers. -/
open Finset

private abbrev Rows := Fin 6 ⊕ (Fin 37 ⊕ Fin 68)
private abbrev Points := Fin 19 ⊕ Fin 92
private abbrev mid (b : Fin 37) : Rows := .inr (.inl b)

private def D (p : Fin 19) := (([[0,1,2,3],[0,4],[0,5],[1,4],[1,5],[2,4],[2,5],[3,4],[3,5],
    [0],[0],[1],[1],[2],[2],[3],[3],[4],[5]] : List (List (Fin 6)))[p.val]!).toFinset
private def E (q : Fin 92) := (([[4,5]] ++ (List.finRange 6).flatMap fun a =>
    List.replicate (if 4 ≤ a.val then 5 else 6) [a])[q.val]!).toFinset
private def g (c : Fin 68) := ((List.finRange 19).flatMap fun p => List.replicate ((D p).card + 2) p)[c.val]!

private def alpha (r : Fin 19) : Equiv.Perm (Fin 6) :=
  match r.val with
  | 11 => Equiv.refl _
  | 12 => Equiv.refl _
  | 13 => Equiv.swap 1 2
  | 14 => Equiv.swap 1 2
  | 15 => Equiv.swap 1 3
  | 16 => Equiv.swap 1 3
  | _ => Equiv.refl _

private def pi (r : Fin 19) : Equiv.Perm (Fin 19) :=
  match r.val with
  | 11 => Equiv.refl _
  | 12 => Equiv.swap 11 12
  | 13 => Equiv.swap 3 5 * Equiv.swap 4 6 * Equiv.swap 11 13 * Equiv.swap 12 14
  | 14 => Equiv.swap 3 5 * Equiv.swap 4 6 * Equiv.swap 11 14 * Equiv.swap 12 13
  | 15 => Equiv.swap 3 7 * Equiv.swap 4 8 * Equiv.swap 11 15 * Equiv.swap 12 16
  | 16 => Equiv.swap 3 7 * Equiv.swap 4 8 * Equiv.swap 11 16 * Equiv.swap 12 15
  | _ => Equiv.refl _

private def rho (r : Fin 19) : Equiv.Perm (Fin 68) :=
  match r.val with
  | 11 => Equiv.refl _
  | 12 => Equiv.swap 44 47 * Equiv.swap 45 48 * Equiv.swap 46 49
  | 13 => Equiv.swap 14 22 * Equiv.swap 15 23 * Equiv.swap 16 24 * Equiv.swap 17 25 * Equiv.swap 18 26 * Equiv.swap 19 27 * Equiv.swap 20 28 * Equiv.swap 21 29 * Equiv.swap 44 50 * Equiv.swap 45 51 * Equiv.swap 46 52 * Equiv.swap 47 53 * Equiv.swap 48 54 * Equiv.swap 49 55
  | 14 => Equiv.swap 14 22 * Equiv.swap 15 23 * Equiv.swap 16 24 * Equiv.swap 17 25 * Equiv.swap 18 26 * Equiv.swap 19 27 * Equiv.swap 20 28 * Equiv.swap 21 29 * Equiv.swap 44 53 * Equiv.swap 45 54 * Equiv.swap 46 55 * Equiv.swap 47 50 * Equiv.swap 48 51 * Equiv.swap 49 52
  | 15 => Equiv.swap 14 30 * Equiv.swap 15 31 * Equiv.swap 16 32 * Equiv.swap 17 33 * Equiv.swap 18 34 * Equiv.swap 19 35 * Equiv.swap 20 36 * Equiv.swap 21 37 * Equiv.swap 44 56 * Equiv.swap 45 57 * Equiv.swap 46 58 * Equiv.swap 47 59 * Equiv.swap 48 60 * Equiv.swap 49 61
  | 16 => Equiv.swap 14 30 * Equiv.swap 15 31 * Equiv.swap 16 32 * Equiv.swap 17 33 * Equiv.swap 18 34 * Equiv.swap 19 35 * Equiv.swap 20 36 * Equiv.swap 21 37 * Equiv.swap 44 59 * Equiv.swap 45 60 * Equiv.swap 46 61 * Equiv.swap 47 56 * Equiv.swap 48 57 * Equiv.swap 49 58
  | _ => Equiv.refl _

private def eps (r : Fin 19) : Equiv.Perm (Fin 92) :=
  match r.val with
  | 11 => Equiv.refl _
  | 12 => Equiv.refl _
  | 13 => Equiv.swap 7 13 * Equiv.swap 8 14 * Equiv.swap 9 15 * Equiv.swap 10 16 * Equiv.swap 11 17 * Equiv.swap 12 18
  | 14 => Equiv.swap 7 13 * Equiv.swap 8 14 * Equiv.swap 9 15 * Equiv.swap 10 16 * Equiv.swap 11 17 * Equiv.swap 12 18
  | 15 => Equiv.swap 7 19 * Equiv.swap 8 20 * Equiv.swap 9 21 * Equiv.swap 10 22 * Equiv.swap 11 23 * Equiv.swap 12 24
  | 16 => Equiv.swap 7 19 * Equiv.swap 8 20 * Equiv.swap 9 21 * Equiv.swap 10 22 * Equiv.swap 11 23 * Equiv.swap 12 24
  | _ => Equiv.refl _

private def good (r : Fin 19) : Prop :=
  (∀ (a : Fin 6) (p : Fin 19), alpha r a ∈ D (pi r p) ↔ a ∈ D p) ∧
  (∀ (a : Fin 6) (q : Fin 92), alpha r a ∈ E (eps r q) ↔ a ∈ E q) ∧
  (∀ c : Fin 68, g (rho r c) = pi r (g c)) ∧
  (∀ p : Fin 19, (pi r p = 0 ∨ pi r p = 17 ∨ pi r p = 18) ↔
    (p = 0 ∨ p = 17 ∨ p = 18)) ∧
  (∀ q : Fin 92, (35 ≤ (eps r q).val ∧ (eps r q).val < 43) ↔
    (35 ≤ q.val ∧ q.val < 43)) ∧
  pi r 1 = 1 ∧ pi r 11 = r ∧ pi r 18 = 18

private instance (r : Fin 19) : Decidable (good r) := by unfold good; infer_instance

set_option maxRecDepth 4096 in
set_option maxHeartbeats 6000000 in
private theorem good_at (r : Fin 19)
    (hr : r = 11 ∨ r = 12 ∨ r = 13 ∨ r = 14 ∨ r = 15 ∨ r = 16) : good r := by
  rcases hr with h|h|h|h|h|h <;> subst r <;> decide

theorem OMA.solution : OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1.H1 := by
  intro M meets joins three one fixed row
  have heavy (p : Fin 19) (a : Fin 6) : a ∈ D p ↔ M (.inl a) (.inl p) = true := by
    change a ∈ D p ↔ _
    rw [← show univ.filter (fun d : Fin 6 => M (.inl d) (.inl p) = true) = D p from fixed p]
    simp
  have ne : (1 : Fin 19) ≠ 18 := by decide
  obtain ⟨l, both, _⟩ := joins (.inl 1) (.inl 18) (fun e => ne (Sum.inl.inj e))
  rcases l with a | (b | c)
  · have sep : Disjoint (D 1) (D 18) := by decide
    exact False.elim (disjoint_left.mp sep ((heavy 1 a).mpr both.1) ((heavy 18 a).mpr both.2))
  case inr.inr =>
    let t := univ.filter fun p : Fin 19 => M (.inr (.inr c)) (.inl p) = true
    have h : t.card ≤ 1 := (one c).le
    exact False.elim (ne (card_le_one.mp h 1 (mem_filter.mpr ⟨mem_univ _,both.1⟩)
      18 (mem_filter.mpr ⟨mem_univ _,both.2⟩)))
  let t := univ.filter fun p : Fin 19 => M (mid b) (.inl p) = true
  have card : t.card = 3 := three b
  have h1 : (1 : Fin 19) ∈ t := mem_filter.mpr ⟨mem_univ _,both.1⟩
  have h18 : (18 : Fin 19) ∈ t := mem_filter.mpr ⟨mem_univ _,both.2⟩
  have third : ∃ p ∈ t, p ≠ 1 ∧ p ≠ 18 := by
    by_contra! no
    have sub : t ⊆ {1,18} := by
      intro p hp
      by_cases e : p = 1
      · simp [e]
      · simp [no p hp e]
    have le := card_le_card sub
    simp [ne,card] at le
  obtain ⟨r,hr,n1,n18⟩ := third
  have support : t = {1,r,18} := by
    symm
    apply eq_of_subset_of_card_le
    · exact insert_subset h1 (insert_subset hr (singleton_subset_iff.mpr h18))
    · simp [card, ne, n1.symm, n18]
  have sep (p : Fin 19) (hp : p ∈ t) (nr : r ≠ p) : Disjoint (D r) (D p) := by
    apply disjoint_left.mpr
    intro a ar ap
    have rr := (meets (.inl a) (mid b) (by simp [mid])).unique
      ⟨(heavy r a).mp ar, (mem_filter.mp hr).2⟩ ⟨(heavy p a).mp ap,(mem_filter.mp hp).2⟩
    exact nr (Sum.inl.inj rr)
  have possible : ∀ j : Fin 19, Disjoint (D j) (D 1) → Disjoint (D j) (D 18) →
      j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 ∨ j = 16 := by decide
  obtain ⟨d_ok,e_ok,g_ok,p_ok,q_ok,one_ok,r_ok,end_ok⟩ := good_at r
    (possible r (sep 1 h1 n1) (sep 18 h18 n18))
  have bne : b ≠ 0 := by
    intro e
    subst b
    have bad := both.1
    rw [row] at bad
    exact (by decide : decide ((1 : Fin 19) = 0 ∨ 1 = (17 : Fin 19) ∨ 1 = (18 : Fin 19)) ≠ true) bad
  refine ⟨alpha r, Equiv.swap 1 b, rho r, pi r, eps r, d_ok, e_ok, g_ok, ?_, p_ok, q_ok, ?_⟩
  · exact Equiv.swap_apply_of_ne_of_ne (by decide) (Ne.symm bne)
  · intro p
    rw [Equiv.swap_apply_left]
    have rel : pi r p ∈ t ↔ p = 1 ∨ p = 11 ∨ p = 18 := by
      rw [support]
      simp only [mem_insert, mem_singleton]
      have transfer (x y : Fin 19) (xy : pi r x = y) : pi r p = y ↔ p = x :=
        ⟨fun h => (pi r).injective (h.trans xy.symm), fun h => (congrArg (pi r) h).trans xy⟩
      exact or_congr (transfer 1 1 one_ok) (or_congr (transfer 11 r r_ok) (transfer 18 18 end_ok))
    change M (mid b) (.inl (pi r p)) = _
    by_cases h : p = 1 ∨ p = 11 ∨ p = 18
    · simpa [h] using (mem_filter.mp (rel.mpr h)).2
    · have n : M (mid b) (.inl (pi r p)) ≠ true := fun e =>
        h (rel.mp (mem_filter.mpr ⟨mem_univ _, e⟩))
      simpa [h] using Bool.eq_false_iff.mpr n
