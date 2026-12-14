import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Reduction Erdos723.erdos_723.variants.leq_11.R1.H2.R2.H4.R1.H2.R1.H3.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 of step Erdos723.erdos_723.variants.leq_11.R1.H2.R2.H4.R1.H2.R1.H3.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2
-- Credit: @denstu473

/-! Normalize the distinguished square matching under grid symmetries. -/

namespace OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

open Finset

private abbrev Cell := Fin 10 × Fin 10
private abbrev Family := Fin 9 → Cell → Fin 10

private def marks : Finset Cell := {(0,0), (0,1), (1,0), (1,1), (2,0), (2,1), (3,0), (3,1), (0,2), (0,5), (1,2), (1,3), (2,3), (2,4), (3,4), (3,5)}

private def Valid (F : Family) : Prop :=
  (∀ i, Function.Injective fun x : Cell => (x.1, F i x)) ∧
  (∀ i, Function.Injective fun x : Cell => (x.2, F i x)) ∧
  (∀ i j, i ≠ j → Function.Injective fun x : Cell => (F i x, F j x)) ∧
  (∀ i c, let k := (marks.filter fun x => F i x = c).card
          if i.val = 0 then k = 0 ∨ k = 2 else k = 1 ∨ k = 3)

private def move (F : Family) (r c : Equiv.Perm (Fin 10)) : Family :=
  fun i x => F i (r x.1, c x.2)

private def Preserves (r c : Equiv.Perm (Fin 10)) : Prop :=
  ∀ x : Cell, (r x.1, c x.2) ∈ marks ↔ x ∈ marks

private lemma move_valid {F : Family} (v : Valid F) {r c : Equiv.Perm (Fin 10)}
    (h : Preserves r c) : Valid (move F r c) := by
  let e : Cell ≃ Cell := Equiv.prodCongr r c
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i x y hxy
    have hxy' : (x.1, F i (e x)) = (y.1, F i (e y)) := hxy
    obtain ⟨a, b⟩ := Prod.mk.inj hxy'
    exact e.injective (v.1 i (Prod.ext (congrArg r a) b))
  · intro i x y hxy
    have hxy' : (x.2, F i (e x)) = (y.2, F i (e y)) := hxy
    obtain ⟨a, b⟩ := Prod.mk.inj hxy'
    exact e.injective (v.2.1 i (Prod.ext (congrArg c a) b))
  · intro i j hij x y hxy
    exact e.injective (v.2.2.1 i j hij hxy)
  · intro i a
    have count : (marks.filter fun x => move F r c i x = a).card =
        (marks.filter fun x => F i x = a).card := by
      apply Finset.card_bij (fun x _ => e x)
      · intro x hx
        rw [mem_filter] at hx ⊢
        exact ⟨(h x).mpr hx.1, hx.2⟩
      · intro x hx y hy he
        exact e.injective he
      · intro y hy
        refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
        rw [mem_filter] at hy ⊢
        have hh := h (e.symm y)
        change e (e.symm y) ∈ marks ↔ e.symm y ∈ marks at hh
        refine ⟨hh.mp (by simpa using hy.1), ?_⟩
        change F i (e (e.symm y)) = a
        simpa using hy.2
    simpa only [count] using v.2.2.2 i a

private def Partner (F : Family) (x : Cell) : Prop :=
  x ∈ marks ∧ x ≠ (0, 0) ∧ F 0 x = F 0 (0, 0)

private lemma partner_exists {F : Family} (v : Valid F) : ∃ x, Partner F x := by
  let s := marks.filter fun x => F 0 x = F 0 (0, 0)
  have anchor : (0, 0) ∈ s := mem_filter.mpr ⟨by decide, rfl⟩
  have count : s.card = 2 := by
    have hh : s.card = 0 ∨ s.card = 2 := by simpa only [Fin.val_zero, if_true] using v.2.2.2 0 (F 0 (0, 0))
    have pos := card_pos.mpr ⟨_, anchor⟩
    omega
  by_contra! h
  have sub : s ⊆ {(0, 0)} := by
    intro x hx
    by_contra hn
    have facts := mem_filter.mp hx
    exact h x ⟨facts.1, by simpa using hn, facts.2⟩
  have hc := card_le_card sub
  simp [count] at hc

private def index (x : Cell) : ℕ := 10 * x.1.val + x.2.val

private def matching (F : Family) : ℕ :=
  ∑ e ∈ marks ×ˢ marks,
    if index e.1 < index e.2 ∧ F 0 e.1 = F 0 e.2
    then 2 ^ (100 * index e.1 + index e.2) else 0

private def Canonical (F : Family) (x : Cell) : Prop :=
  ∀ (r c : Equiv.Perm (Fin 10)) (y : Cell), Preserves r c → Partner (move F r c) y →
    index x ≤ index y ∧ (index x = index y → matching F ≤ matching (move F r c))

open scoped Classical in
private lemma canonical_exists {F : Family} (v : Valid F) :
    ∃ G x, Valid G ∧ Partner G x ∧ Canonical G x := by
  let A (n : ℕ) := ∃ G x, Valid G ∧ Partner G x ∧ index x = n
  obtain ⟨x, p⟩ := partner_exists v
  have ha : ∃ n, A n := ⟨index x, F, x, v, p, rfl⟩
  obtain ⟨G, y, g, q, hy⟩ := Nat.find_spec ha
  let B (n : ℕ) := ∃ G x, Valid G ∧ Partner G x ∧ index x = Nat.find ha ∧ matching G = n
  have hb : ∃ n, B n := ⟨matching G, G, y, g, q, hy, rfl⟩
  obtain ⟨G, x, g, p, hx, hw⟩ := Nat.find_spec hb
  refine ⟨G, x, g, p, ?_⟩
  intro r c y h q
  have mv := move_valid g h
  refine ⟨hx ▸ Nat.find_min' ha ⟨move G r c, y, mv, q, rfl⟩, ?_⟩
  intro he
  rw [hw]
  exact Nat.find_min' hb ⟨move G r c, y, mv, q, he.symm.trans hx, rfl⟩

private lemma exclude_earlier {F : Family} {x y : Cell}
    (p : Partner F x) (h : Canonical F x) (r c : Equiv.Perm (Fin 10))
    (pres : Preserves r c) (hy : y ∈ marks) (hne : y ≠ (0, 0))
    (small : index y < index x)
    (endpoints : ((r y.1, c y.2) = x ∧ (r 0, c 0) = ((0, 0) : Cell)) ∨
      ((r y.1, c y.2) = ((0, 0) : Cell) ∧ (r 0, c 0) = x)) : False := by
  have pe : Partner (move F r c) y := by
    refine ⟨hy, hne, ?_⟩
    change F 0 (r y.1, c y.2) = F 0 (r 0, c 0)
    rcases endpoints with ⟨a, b⟩ | ⟨a, b⟩
    · simpa only [a, b] using p.2.2
    · simpa only [a, b] using p.2.2.symm
  exact (not_le_of_gt small) (h r c y pres pe).1

private lemma partner_off_axes {F : Family} {x : Cell} (v : Valid F) (p : Partner F x) :
    x.1 ≠ 0 ∧ x.2 ≠ 0 := by
  exact ⟨fun h => p.2.1 (v.1 0 (Prod.ext h p.2.2)),
    fun h => p.2.1 (v.2.1 0 (Prod.ext h p.2.2))⟩

def H1 : Prop :=
  ∀ F x, Valid F → Partner F x → Canonical F x →
    (x = (1, 1)) → False

def H2 : Prop :=
  ∀ F x, Valid F → Partner F x → Canonical F x →
    (x = (1, 2) ∨ x = (1, 3)) → False

def H3 : Prop :=
  ∀ F x, Valid F → Partner F x → Canonical F x →
    (x = (2, 1)) → False

def H4 : Prop :=
  ∀ F x, Valid F → Partner F x → Canonical F x →
    (x = (2, 3)) → False

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 h3 h4
  change ¬ ∃ F, Valid F
  rintro ⟨F, v⟩
  obtain ⟨G, x, g, p, h⟩ := canonical_exists v
  have possibilities : ∀ x : Cell, x ∈ marks → x.1 ≠ 0 → x.2 ≠ 0 →
      x = (1, 1) ∨ x = (1, 2) ∨ x = (1, 3) ∨ x = (2, 1) ∨ x = (2, 3) ∨ x = (2, 4) ∨ x = (3, 1) ∨ x = (3, 4) ∨ x = (3, 5) := by decide
  obtain ⟨a, b⟩ := partner_off_axes g p
  rcases possibilities x p.1 a b with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h1 G (1, 1) g p h (rfl)
  · exact h2 G (1, 2) g p h (Or.inl rfl)
  · exact h2 G (1, 3) g p h (Or.inr rfl)
  · exact h3 G (2, 1) g p h (rfl)
  · exact h4 G (2, 3) g p h (rfl)
  · exact exclude_earlier p h (y := (2, 3)) ((Equiv.swap 1 3)) ((Equiv.swap 3 4).trans ((Equiv.swap 2 5)))
      (by unfold Preserves; decide) (by decide) (by decide) (by decide) (by decide)
  · exact exclude_earlier p h (y := (1, 1)) ((Equiv.swap 1 3)) ((Equiv.swap 3 4).trans ((Equiv.swap 2 5)))
      (by unfold Preserves; decide) (by decide) (by decide) (by decide) (by decide)
  · exact exclude_earlier p h (y := (1, 3)) ((Equiv.swap 1 3)) ((Equiv.swap 3 4).trans ((Equiv.swap 2 5)))
      (by unfold Preserves; decide) (by decide) (by decide) (by decide) (by decide)
  · exact exclude_earlier p h (y := (1, 2)) ((Equiv.swap 1 3)) ((Equiv.swap 3 4).trans ((Equiv.swap 2 5)))
      (by unfold Preserves; decide) (by decide) (by decide) (by decide) (by decide)

end OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
