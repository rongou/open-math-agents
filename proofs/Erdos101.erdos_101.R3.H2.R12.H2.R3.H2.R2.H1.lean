import OMAReductions.R_Erdos101_erdos_101_R3_H2_R12_H2_R3_H2_R2

-- Step Erdos101.erdos_101.R3.H2.R12.H2.R3.H2.R2.H1: hypothesis H1 of reduction Erdos101.erdos_101.R3.H2.R12.H2.R3.H2.R2
-- H1 := a bipartite relation with n^2 <= k e(X,Y) has nonempty parts with min degrees >= n/(4k).
-- Proof: prune by strong induction on |P| + |Q|. Delete any vertex of degree < n/(4k) on either
-- side. The invariant n (|P| + |Q|) <= 2k e(P,Q) with e > 0 survives each deletion (strictly),
-- and at the end e > 0 makes both parts nonempty.

open scoped Classical

namespace OMA.E101E1B

variable {α β : Type}

noncomputable def E (R : α → β → Prop) (P : Finset α) (Q : Finset β) : ℕ := ∑ x ∈ P, (Q.filter (R x)).card

lemma E_swap (R : α → β → Prop) (P : Finset α) (Q : Finset β) :
    E R P Q = ∑ y ∈ Q, (P.filter (fun x => R x y)).card :=
  Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := P) (t := Q) (r := R)

lemma prune2 (R : α → β → Prop) (k n : ℕ) :
    ∀ (m : ℕ) (P : Finset α) (Q : Finset β), P.card + Q.card = m → 0 < E R P Q →
    n * (P.card + Q.card) ≤ 2 * k * E R P Q →
    ∃ P' ⊆ P, ∃ Q' ⊆ Q, P'.Nonempty ∧ Q'.Nonempty ∧
      (∀ x ∈ P', n ≤ 4 * k * (Q'.filter (R x)).card) ∧
      (∀ y ∈ Q', n ≤ 4 * k * (P'.filter (fun x => R x y)).card) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro P Q hm hpos hle
    by_cases hX : ∃ x ∈ P, 4 * k * (Q.filter (R x)).card < n
    · obtain ⟨x, hx, hlow⟩ := hX
      have hs : E R (P.erase x) Q + (Q.filter (R x)).card = E R P Q :=
        Finset.sum_erase_add P (fun x => (Q.filter (R x)).card) hx
      have hc : (P.erase x).card + 1 = P.card := Finset.card_erase_add_one hx
      set d := (Q.filter (R x)).card
      set e := E R (P.erase x) Q
      have h1 : n * ((P.erase x).card + Q.card) < 2 * k * e := by
        have : n * (P.card + Q.card) = n * ((P.erase x).card + Q.card) + n := by
          rw [← hc]; ring
        have h2 : 2 * k * E R P Q = 2 * k * e + 2 * k * d := by rw [← hs]; ring
        have h3 : 2 * k * d ≤ 4 * k * d := by nlinarith
        omega
      have hepos : 0 < e := by
        rcases Nat.eq_zero_or_pos e with h0 | h0
        · rw [h0, mul_zero] at h1; omega
        · exact h0
      obtain ⟨P', hP', Q', hQ', h⟩ := ih _ (by omega) (P.erase x) Q rfl hepos h1.le
      exact ⟨P', hP'.trans (Finset.erase_subset _ _), Q', hQ', h⟩
    by_cases hY : ∃ y ∈ Q, 4 * k * (P.filter (fun x => R x y)).card < n
    · obtain ⟨y, hy, hlow⟩ := hY
      have hs : E R P (Q.erase y) + (P.filter (fun x => R x y)).card = E R P Q := by
        rw [E_swap, E_swap]
        exact Finset.sum_erase_add Q (fun y => (P.filter (fun x => R x y)).card) hy
      have hc : (Q.erase y).card + 1 = Q.card := Finset.card_erase_add_one hy
      set d := (P.filter (fun x => R x y)).card
      set e := E R P (Q.erase y)
      have h1 : n * (P.card + (Q.erase y).card) < 2 * k * e := by
        have : n * (P.card + Q.card) = n * (P.card + (Q.erase y).card) + n := by
          rw [← hc]; ring
        have h2 : 2 * k * E R P Q = 2 * k * e + 2 * k * d := by rw [← hs]; ring
        have h3 : 2 * k * d ≤ 4 * k * d := by nlinarith
        omega
      have hepos : 0 < e := by
        rcases Nat.eq_zero_or_pos e with h0 | h0
        · rw [h0, mul_zero] at h1; omega
        · exact h0
      obtain ⟨P', hP', Q', hQ', h⟩ := ih _ (by omega) P (Q.erase y) rfl hepos h1.le
      exact ⟨P', hP', Q', hQ'.trans (Finset.erase_subset _ _), h⟩
    push_neg at hX hY
    have hne : E R P Q ≠ 0 := hpos.ne'
    obtain ⟨x, hx, hx0⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    obtain ⟨y, hy⟩ := Finset.card_pos.1 (Nat.pos_of_ne_zero hx0)
    exact ⟨P, subset_rfl, Q, subset_rfl, ⟨x, hx⟩, ⟨y, (Finset.mem_filter.1 hy).1⟩, hX, hY⟩

end OMA.E101E1B

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R12_H2_R3_H2_R2.H1 := by
  intro k n X Y R hn hX hY hbig
  have hEq : ((X ×ˢ Y).filter (fun e => R e.1 e.2)).card = OMA.E101E1B.E R X Y := by
    rw [Finset.card_filter, Finset.sum_product]
    unfold OMA.E101E1B.E
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.card_filter]
  rw [hEq] at hbig
  have hn2 : 0 < n ^ 2 := by positivity
  have hpos : 0 < OMA.E101E1B.E R X Y := by
    rcases Nat.eq_zero_or_pos (OMA.E101E1B.E R X Y) with h0 | h0
    · rw [h0, mul_zero] at hbig; omega
    · exact h0
  have hle : n * (X.card + Y.card) ≤ 2 * k * OMA.E101E1B.E R X Y := by
    have : n * (X.card + Y.card) ≤ n * (n + n) := Nat.mul_le_mul_left _ (by omega)
    nlinarith
  exact OMA.E101E1B.prune2 R k n _ X Y rfl hpos hle
