import OMAReductions.R_arxiv_2203_16658_R2

-- Proof of step H1 of reduction arxiv-2203.16658.R2: every subset of size at most 4 of an
-- abelian group that avoids 0 is sequenceable.
-- Credit: @bigdegenenergy

namespace OMA_H1_aux

open OMA.S_arxiv_2203_16658

variable {G : Type} [AddCommGroup G]

/-- The partial-sum condition of `Sequenceable`. -/
def TP (l : List G) : Prop := ∀ i j : ℕ, i < j → j ≤ l.length →
  (l.take i).sum = (l.take j).sum → i = 0 ∧ j = l.length

theorem mk4 (x1 x2 x3 x4 : G)
    (H : x1 ≠ 0 ∧ x2 ≠ 0 ∧ x3 ≠ 0 ∧ x4 ≠ 0 ∧ x1 ≠ x2 ∧ x1 ≠ x3 ∧ x1 ≠ x4 ∧ x2 ≠ x3 ∧ x2 ≠ x4 ∧
      x3 ≠ x4 ∧ x1 + x2 ≠ 0 ∧ x2 + x3 ≠ 0 ∧ x3 + x4 ≠ 0 ∧ x1 + x2 + x3 ≠ 0 ∧
      x2 + x3 + x4 ≠ 0) :
    ∃ l : List G, l.Nodup ∧ (∀ x, x ∈ l ↔ x = x1 ∨ x = x2 ∨ x = x3 ∨ x = x4) ∧ TP l := by
  obtain ⟨h1, h2, h3, h4, d12, d13, d14, d23, d24, d34, h12, h23, h34, h123, h234⟩ := H
  refine ⟨[x1, x2, x3, x4], ?_, ?_, ?_⟩
  · simp [List.nodup_cons]
    grind
  · intro x; simp
  · intro i j hij hj h
    simp only [List.length_cons, List.length_nil] at hj
    interval_cases j <;> interval_cases i
    all_goals (try simp at h ⊢)
    all_goals grind

theorem mk3 (x1 x2 x3 : G)
    (H : x1 ≠ 0 ∧ x2 ≠ 0 ∧ x3 ≠ 0 ∧ x1 ≠ x2 ∧ x1 ≠ x3 ∧ x2 ≠ x3 ∧
      x1 + x2 ≠ 0 ∧ x2 + x3 ≠ 0) :
    ∃ l : List G, l.Nodup ∧ (∀ x, x ∈ l ↔ x = x1 ∨ x = x2 ∨ x = x3) ∧ TP l := by
  obtain ⟨h1, h2, h3, d12, d13, d23, h12, h23⟩ := H
  refine ⟨[x1, x2, x3], ?_, ?_, ?_⟩
  · simp [List.nodup_cons]
    grind
  · intro x; simp
  · intro i j hij hj h
    simp only [List.length_cons, List.length_nil] at hj
    interval_cases j <;> interval_cases i
    all_goals (try simp at h ⊢)
    all_goals grind

theorem key3 (a b c : G) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (dab : a ≠ b) (dac : a ≠ c)
    (dbc : b ≠ c) :
    ∃ l : List G, l.Nodup ∧ (∀ x, x ∈ l ↔ x = a ∨ x = b ∨ x = c) ∧ TP l := by
  by_cases p1 : a + b = 0
  · obtain ⟨l, hn, hm, ht⟩ := mk3 a c b (by and_intros <;> grind)
    exact ⟨l, hn, fun x => (hm x).trans (by tauto), ht⟩
  by_cases p2 : a + c = 0
  · obtain ⟨l, hn, hm, ht⟩ := mk3 a b c (by and_intros <;> grind)
    exact ⟨l, hn, fun x => (hm x).trans (by tauto), ht⟩
  · obtain ⟨l, hn, hm, ht⟩ := mk3 b a c (by and_intros <;> grind)
    exact ⟨l, hn, fun x => (hm x).trans (by tauto), ht⟩

/-- The case where the total sum equals `x`. -/
theorem caseT (x y z w : G) (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) (hw : w ≠ 0)
    (dxy : x ≠ y) (dxz : x ≠ z) (dxw : x ≠ w) (dyz : y ≠ z) (dyw : y ≠ w) (dzw : z ≠ w)
    (hT : y + z + w = 0) :
    ∃ l : List G, l.Nodup ∧ (∀ v, v ∈ l ↔ v = x ∨ v = y ∨ v = z ∨ v = w) ∧ TP l := by
  by_cases p1 : x + y = 0
  · obtain ⟨l, hn, hm, ht⟩ := mk4 z x w y (by and_intros <;> grind)
    exact ⟨l, hn, fun v => (hm v).trans (by tauto), ht⟩
  by_cases p2 : x + z = 0
  · obtain ⟨l, hn, hm, ht⟩ := mk4 y x w z (by and_intros <;> grind)
    exact ⟨l, hn, fun v => (hm v).trans (by tauto), ht⟩
  · obtain ⟨l, hn, hm, ht⟩ := mk4 y x z w (by and_intros <;> grind)
    exact ⟨l, hn, fun v => (hm v).trans (by tauto), ht⟩

theorem key4 (a b c d : G) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0)
    (dab : a ≠ b) (dac : a ≠ c) (dad : a ≠ d) (dbc : b ≠ c) (dbd : b ≠ d) (dcd : c ≠ d) :
    ∃ l : List G, l.Nodup ∧ (∀ v, v ∈ l ↔ v = a ∨ v = b ∨ v = c ∨ v = d) ∧ TP l := by
  by_cases tA : b + c + d = 0
  · exact caseT a b c d ha hb hc hd dab dac dad dbc dbd dcd tA
  by_cases tB : a + c + d = 0
  · obtain ⟨l, hn, hm, ht⟩ := caseT b a c d hb ha hc hd dab.symm dbc dbd dac dad dcd tB
    exact ⟨l, hn, fun v => (hm v).trans (by tauto), ht⟩
  by_cases tC : a + b + d = 0
  · obtain ⟨l, hn, hm, ht⟩ := caseT c a b d hc ha hb hd dac.symm dbc.symm dcd dab dad dbd tC
    exact ⟨l, hn, fun v => (hm v).trans (by tauto), ht⟩
  by_cases tD : a + b + c = 0
  · obtain ⟨l, hn, hm, ht⟩ :=
      caseT d a b c hd ha hb hc dad.symm dbd.symm dcd.symm dab dac dbc tD
    exact ⟨l, hn, fun v => (hm v).trans (by tauto), ht⟩
  by_cases p1 : a + b = 0
  · obtain ⟨l, hn, hm, ht⟩ := mk4 a c b d (by and_intros <;> grind)
    exact ⟨l, hn, fun v => (hm v).trans (by tauto), ht⟩
  by_cases p2 : b + c = 0
  · obtain ⟨l, hn, hm, ht⟩ := mk4 b a c d (by and_intros <;> grind)
    exact ⟨l, hn, fun v => (hm v).trans (by tauto), ht⟩
  by_cases p3 : c + d = 0
  · obtain ⟨l, hn, hm, ht⟩ := mk4 a c b d (by and_intros <;> grind)
    exact ⟨l, hn, fun v => (hm v).trans (by tauto), ht⟩
  · obtain ⟨l, hn, hm, ht⟩ := mk4 a b c d (by and_intros <;> grind)
    exact ⟨l, hn, fun v => (hm v).trans (by tauto), ht⟩

end OMA_H1_aux

open OMA_H1_aux in
theorem OMA.solution : OMA.R_arxiv_2203_16658_R2.H1 := by
  intro G _ S h0 hc
  classical
  interval_cases hS : S.card
  · rw [Finset.card_eq_zero] at hS
    subst hS
    refine ⟨[], List.nodup_nil, by simp, ?_⟩
    intro i j hij hj
    simp at hj
    omega
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hS
    refine ⟨[a], by simp, by simp, ?_⟩
    intro i j hij hj _
    simp only [List.length_cons, List.length_nil] at hj ⊢
    omega
  · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hS
    simp at h0
    refine ⟨[a, b], by simp [hab], by simp, ?_⟩
    intro i j hij hj h
    simp only [List.length_cons, List.length_nil] at hj
    interval_cases j <;> interval_cases i
    all_goals (try simp at h ⊢)
    all_goals grind
  · obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hS
    simp at h0
    obtain ⟨l, hn, hm, ht⟩ := key3 a b c (by grind) (by grind) (by grind) hab hac hbc
    exact ⟨l, hn, fun x => (hm x).trans (by simp), ht⟩
  · obtain ⟨a, t, hat, rfl, ht3⟩ := Finset.card_eq_succ.mp hS
    obtain ⟨b, c, d, hbc, hbd, hcd, rfl⟩ := Finset.card_eq_three.mp ht3
    simp at h0 hat
    obtain ⟨l, hn, hm, ht⟩ := key4 a b c d (by grind) (by grind) (by grind) (by grind)
      (by grind) (by grind) (by grind) hbc hbd hcd
    exact ⟨l, hn, fun x => (hm x).trans (by simp), ht⟩
