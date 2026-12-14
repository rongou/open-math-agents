import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Interior triples for three more disjoint pairs of heavy-line supports. -/

-- Source: reductions/Erdos723.erdos_723.variants.leq_11.R1.H2.R2.H4.R1.H2.R1.H3.R1.H3.R1.H2.R1.H2.R1.H2.R1.H3.R1.lean
-- Credit: @denstu473 for the incidence model and third-point argument.
namespace OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1

open Finset
open scoped Classical

private abbrev Rows := Fin 6 ⊕ (Fin 37 ⊕ Fin 68)
private abbrev Points := Fin 19 ⊕ Fin 92
private abbrev Model := Rows → Points → Bool

private abbrev T (M : Model) (b : Fin 37) := M (.inr (.inl b))

private def D (p : Fin 19) : Finset (Fin 6) :=
  (([[0,1,2,3],[0,4,5],[1,4],[1,5],[2,4],[2,5],[3,4],[3,5],
    [0],[0],[0],[1],[1],[2],[2],[3],[3],[4],[5]] : List (List (Fin 6)))[p.val]!).toFinset

private def g (c : Fin 68) : Fin 19 :=
  ((List.finRange 19).flatMap fun p => List.replicate ((D p).card + 2) p)[c.val]!

private abbrev ext0 (q : Fin 92) : Prop := 36 ≤ q.val ∧ q.val < 44
private abbrev ext1 (q : Fin 92) : Prop := q.val = 18 ∨ q.val = 36 ∨ (44 ≤ q.val ∧ q.val < 50)
private abbrev ext2 (q : Fin 92) : Prop := q.val = 12 ∨ q.val = 37 ∨ (50 ≤ q.val ∧ q.val < 56)
private abbrev ext3 (q : Fin 92) : Prop := q.val = 6 ∨ q.val = 38 ∨ (56 ≤ q.val ∧ q.val < 62)

private def bucket (q : Fin 92) : Nat := if q.val < 36 then q.val / 6 else 6

private def Same (q r : Fin 92) : Prop :=
  bucket q = bucket r ∧ (ext0 q ↔ ext0 r) ∧ (ext1 q ↔ ext1 r) ∧
  (ext2 q ↔ ext2 r) ∧ (ext3 q ↔ ext3 r) ∧
  (q = 0 ↔ r = 0) ∧ (q = 19 ↔ r = 19) ∧ (q = 39 ↔ r = 39)

private def Base (M : Model) : Prop :=
  (∀ l, (univ.filter fun p => M l p = true).card = 11) ∧
  (∀ p, (univ.filter fun l => M l p = true).card = 11) ∧
  (∀ l m, l ≠ m → ∃! p, M l p = true ∧ M m p = true) ∧
  (∀ p q, p ≠ q → ∃! l, M l p = true ∧ M l q = true) ∧
  (∀ b : Fin 37, (univ.filter fun p : Fin 19 => T M b (.inl p) = true).card = 3) ∧
  (∀ p : Fin 19, (univ.filter fun b : Fin 37 => T M b (.inl p) = true).card + 2*(D p).card = 9) ∧
  (∀ q : Fin 92, (univ.filter fun b : Fin 37 => T M b (.inr q) = true).card = if q.val < 36 then 2 else 4) ∧
  (∀ a p, M (.inl a) (.inl p) = decide (a ∈ D p)) ∧
  (∀ a q, M (.inl a) (.inr q) = decide (q.val < 36 ∧ q.val / 6 = a.val)) ∧
  (∀ c p, M (.inr (.inr c)) (.inl p) = decide (g c = p)) ∧
  (∀ p, T M 0 (.inl p) = decide (p = 0 ∨ p = 17 ∨ p = 18)) ∧
  (∀ p, T M 1 (.inl p) = decide (p = 1 ∨ p = 11 ∨ p = 13)) ∧
  (∀ p, T M 2 (.inl p) = decide (p = 1 ∨ p = 12 ∨ p = 15)) ∧
  (∀ p, T M 3 (.inl p) = decide (p = 1 ∨ p = 14 ∨ p = 16)) ∧
  (∀ q, T M 0 (.inr q) = decide (ext0 q)) ∧
  (∀ q, T M 1 (.inr q) = decide (ext1 q)) ∧
  (∀ q, T M 2 (.inr q) = decide (ext2 q)) ∧
  (∀ q, T M 3 (.inr q) = decide (ext3 q))

private def Packed (M : Model) : Prop :=
  ∀ q r : Fin 92, Same q r → q < r → T M 4 (.inr r) = true → T M 4 (.inr q) = true

private def Leaf (M : Model) : Prop :=
  (∀ p, T M 4 (.inl p) = decide (p = 2 ∨ p = 5 ∨ p = 15)) ∧
  T M 4 (.inr 0) = true ∧
  (T M 4 (.inr 36) = true ∨ T M 4 (.inr 38) = true ∨ T M 4 (.inr 39) = true) ∧
  (∀ b p u v, 8 ≤ p.val → p.val < 11 → 2 ≤ u.val → u.val < v.val → v.val < 8 →
    T M b (.inl p) = true → T M b (.inl u) = true → T M b (.inl v) = false)

private def Triple (M : Model) (p q r : Fin 19) : Prop :=
  ∃ b : Fin 37, T M b (.inl p) = true ∧ T M b (.inl q) = true ∧ T M b (.inl r) = true

private theorem join_eq {M : Model} (base : Base M) {p q : Points} (ne : p ≠ q)
    {l m : Rows} (lp : M l p = true) (lq : M l q = true) (mp : M m p = true)
    (mq : M m q = true) : l = m := by
  obtain ⟨_, _, only⟩ := base.2.2.2.1 p q ne
  exact (only l ⟨lp, lq⟩).trans (only m ⟨mp, mq⟩).symm

private theorem third_point {M : Model} (base : Base M) {p q : Fin 19}
    (ne : p ≠ q) (disj : Disjoint (D p) (D q)) :
    ∃ r : Fin 19, r ≠ p ∧ r ≠ q ∧ Disjoint (D r) (D p) ∧ Disjoint (D r) (D q) ∧
      Triple M p q r := by
  obtain ⟨l, ⟨hp, hq⟩, _⟩ := base.2.2.2.1 (.inl p) (.inl q) (fun h => ne (Sum.inl.inj h))
  have heavy := base.2.2.2.2.2.2.2.1
  have short := base.2.2.2.2.2.2.2.2.2.1
  rcases l with a | (b | c)
  · rw [heavy, decide_eq_true_eq] at hp hq
    exact (disjoint_left.mp disj hp hq).elim
  · let S := univ.filter fun t : Fin 19 => T M b (.inl t) = true
    have size : S.card = 3 := base.2.2.2.2.1 b
    have extra : ∃ r ∈ S, r ≠ p ∧ r ≠ q := by
      by_contra! h
      have sub : S ⊆ {p, q} := by
        intro r hr
        by_cases rp : r = p
        · simp [rp]
        · simp [h r hr rp]
      have le := card_le_card sub
      simp [size, ne] at le
    obtain ⟨r, hr, rp, rq⟩ := extra
    have hit := (mem_filter.mp hr).2
    have apart (s : Fin 19) (rs : r ≠ s) (hs : T M b (.inl s) = true) :
        Disjoint (D r) (D s) := by
      apply disjoint_left.mpr
      intro a ar as'
      have eq := join_eq base (fun h => rs (Sum.inl.inj h)) hit hs
        ((heavy a r).trans (decide_eq_true ar)) ((heavy a s).trans (decide_eq_true as'))
      cases eq
    exact ⟨r, rp, rq, apart p rp hp, apart q rq hq, b, hp, hq, hit⟩
  · rw [short, decide_eq_true_eq] at hp hq
    exact (ne (hp.symm.trans hq)).elim

private theorem narrow {M : Model} (base : Base M) (leaf : Leaf M)
    (p q i j : Fin 19) (lo : 2 ≤ p.val) (mid : p.val < q.val) (hi : q.val < 8)
    (apart : Disjoint (D p) (D q))
    (choices : ∀ r : Fin 19, Disjoint (D r) (D p) → Disjoint (D r) (D q) →
      (8 ≤ r.val ∧ r.val < 11) ∨ r = i ∨ r = j) :
    Triple M p q i ∨ Triple M p q j := by
  have ne : p ≠ q := fun h => (ne_of_lt mid) (congrArg Fin.val h)
  obtain ⟨r, _, _, dp, dq, hit⟩ := third_point base ne apart
  rcases choices r dp dq with ⟨h8, h11⟩ | h | h
  · obtain ⟨b, bp, bq, br⟩ := hit
    have off := leaf.2.2.2 b r p q h8 h11 lo mid hi br bp
    rw [off] at bq
    contradiction
  · exact Or.inl (h ▸ hit)
  · exact Or.inr (h ▸ hit)

def H1 : Prop :=
  ¬ ∃ M : Model, Base M ∧ Leaf M ∧ Packed M ∧ Triple M 2 7 14 ∧ Triple M 5 6 11 ∧
    Triple M 4 7 11 ∧ Triple M 3 6 13 ∧ (Triple M 3 4 15 ∨ Triple M 3 4 16)

def H2 : Prop :=
  ¬ ∃ M : Model, Base M ∧ Leaf M ∧ Packed M ∧ Triple M 2 7 14 ∧ Triple M 5 6 11 ∧
    Triple M 4 7 11 ∧ Triple M 3 6 14 ∧ (Triple M 3 4 15 ∨ Triple M 3 4 16)

def H3 : Prop :=
  ¬ ∃ M : Model, Base M ∧ Leaf M ∧ Packed M ∧ Triple M 2 7 14 ∧ Triple M 5 6 11 ∧
    Triple M 4 7 12 ∧ Triple M 3 6 13 ∧ (Triple M 3 4 15 ∨ Triple M 3 4 16)

def H4 : Prop :=
  ¬ ∃ M : Model, Base M ∧ Leaf M ∧ Packed M ∧ Triple M 2 7 14 ∧ Triple M 5 6 11 ∧
    Triple M 4 7 12 ∧ Triple M 3 6 14 ∧ (Triple M 3 4 15 ∨ Triple M 3 4 16)

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1.H3 := by
  intro h1 h2 h3 h4
  change ¬ ∃ M : Model, Base M ∧ Leaf M ∧ Packed M ∧ Triple M 2 7 14 ∧ Triple M 5 6 11
  rintro ⟨M, base, leaf, packed, u, v⟩
  have p47 := narrow base leaf 4 7 11 12 (by decide) (by decide) (by decide) (by decide) (by decide)
  have p36 := narrow base leaf 3 6 13 14 (by decide) (by decide) (by decide) (by decide) (by decide)
  have p34 := narrow base leaf 3 4 15 16 (by decide) (by decide) (by decide) (by decide) (by decide)
  rcases p47 with a | a <;> rcases p36 with b | b
  · exact h1 ⟨M, base, leaf, packed, u, v, a, b, p34⟩
  · exact h2 ⟨M, base, leaf, packed, u, v, a, b, p34⟩
  · exact h3 ⟨M, base, leaf, packed, u, v, a, b, p34⟩
  · exact h4 ⟨M, base, leaf, packed, u, v, a, b, p34⟩

end OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1
