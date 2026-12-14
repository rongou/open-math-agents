import OMAReductions.R_mo_382510_R1

-- Step mo-382510.R1.H3: hypothesis H3 of reduction mo-382510.R1
-- Credit: @MatEE404
-- H3 := for n > 0 the words of length n whose colors alternate number 2 * 8^(n/2) (n even)
-- and 6 * 8^(n/2) (n odd).
-- Proof: for n > 0 a word alternates iff its color at i is (c = parity of i) for one c : Bool
-- (the two cases are disjoint, decided at position 0). For fixed c the words form a product
-- over positions of letter sets of size 2 (first color) or 4 (second color); the products
-- over range n are computed by induction in steps of two.

open OMA.S_mo_382510 (Letter Word firstColor)

namespace OMA_mo382510_H3

def g (c : Bool) (k : ℕ) : ℕ := if c = decide (k % 2 = 0) then 2 else 4

def Q (n : ℕ) (c : Bool) (u : Word n) : Prop :=
  ∀ i : Fin n, (firstColor (u i) ↔ c = decide (i.val % 2 = 0))

lemma card_letter (c : Bool) (k : ℕ)
    [Fintype {l : Letter // firstColor l ↔ c = decide (k % 2 = 0)}] :
    Fintype.card {l : Letter // firstColor l ↔ c = decide (k % 2 = 0)} = g c k := by
  unfold g
  by_cases hX : c = decide (k % 2 = 0)
  · rw [if_pos hX]
    have e : {l : Letter // firstColor l ↔ c = decide (k % 2 = 0)} ≃ {l : Letter // l.1 = 0} :=
      Equiv.subtypeEquivRight (fun l => by simp only [firstColor, hX, iff_true])
    rw [Fintype.card_congr e]
    decide
  · rw [if_neg hX]
    have e : {l : Letter // firstColor l ↔ c = decide (k % 2 = 0)} ≃ {l : Letter // l.1 ≠ 0} :=
      Equiv.subtypeEquivRight (fun l => by simp only [firstColor, hX, iff_false])
    rw [Fintype.card_congr e]
    decide

lemma prod_even (c : Bool) (m : ℕ) : ∏ k ∈ Finset.range (2 * m), g c k = 8 ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, Finset.prod_range_succ,
      Finset.prod_range_succ, ih]
    have h1 : (2 * m) % 2 = 0 := by omega
    have h2 : (2 * m + 1) % 2 = 1 := by omega
    cases c <;> simp [g, h1, h2, pow_succ] <;> ring

lemma prod_odd (c : Bool) (m : ℕ) :
    ∏ k ∈ Finset.range (2 * m + 1), g c k = (if c then 2 else 4) * 8 ^ m := by
  rw [Finset.prod_range_succ, prod_even]
  have h1 : (2 * m) % 2 = 0 := by omega
  cases c <;> simp [g, h1] <;> ring

lemma card_Q (n : ℕ) (c : Bool) [Fintype {u : Word n // Q n c u}] :
    Fintype.card {u : Word n // Q n c u} = ∏ k ∈ Finset.range n, g c k := by
  classical
  have e : {u : Word n // Q n c u} ≃
      ∀ i : Fin n, {l : Letter // firstColor l ↔ c = decide (i.val % 2 = 0)} := by
    exact { toFun := fun u i => ⟨u.1 i, u.2 i⟩
            invFun := fun f => ⟨fun i => (f i).1, fun i => (f i).2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
  rw [Fintype.card_congr e, Fintype.card_pi]
  rw [← Fin.prod_univ_eq_prod_range (fun k => g c k) n]
  apply Finset.prod_congr rfl
  intro i _
  exact card_letter c i.val

lemma alt_iff (n : ℕ) (hn : 0 < n) (u : Word n) :
    (¬ ∃ (i : Fin n) (hi : i.val + 1 < n),
      firstColor (u i) ↔ firstColor (u ⟨i.val + 1, hi⟩)) ↔ (Q n true u ∨ Q n false u) := by
  constructor
  · intro h
    have key : ∀ k (hk : k < n), (firstColor (u ⟨k, hk⟩) ↔
        (firstColor (u ⟨0, hn⟩) ↔ k % 2 = 0)) := by
      intro k
      induction k with
      | zero => intro hk; exact ⟨fun h => ⟨fun _ => Nat.zero_mod 2, fun _ => h⟩, fun h => h.2 (Nat.zero_mod 2)⟩
      | succ k ih =>
        intro hk
        have ih' := ih (by omega)
        have hne : ¬ (firstColor (u ⟨k, by omega⟩) ↔ firstColor (u ⟨k + 1, hk⟩)) :=
          fun hh => h ⟨⟨k, by omega⟩, hk, hh⟩
        have hpar : (k + 1) % 2 = 0 ↔ ¬ (k % 2 = 0) := by omega
        rw [hpar]
        tauto
    by_cases h0 : firstColor (u ⟨0, hn⟩)
    · left
      intro i
      have := key i.val i.isLt
      simp only [Fin.eta] at this
      simp only [h0, true_iff] at this
      simp [this]
    · right
      intro i
      have := key i.val i.isLt
      simp only [Fin.eta] at this
      simp only [h0, false_iff] at this
      simp [this]
  · rintro hQ ⟨i, hi, hh⟩
    have hpar : (i.val + 1) % 2 = 0 ↔ ¬ (i.val % 2 = 0) := by omega
    rcases hQ with hQ | hQ
    · have a := hQ i
      have b := hQ ⟨i.val + 1, hi⟩
      simp only [true_eq_decide_iff] at a b
      rw [hpar] at b
      tauto
    · have a := hQ i
      have b := hQ ⟨i.val + 1, hi⟩
      simp only [false_eq_decide_iff] at a b
      rw [hpar] at b
      tauto

end OMA_mo382510_H3

open OMA_mo382510_H3 in
theorem OMA.solution : OMA.R_mo_382510_R1.H3 := by
  classical
  intro n hn
  rw [Fintype.card_congr (Equiv.subtypeEquivRight (alt_iff n hn))]
  rw [Fintype.card_subtype_or_disjoint _ _ (by
    intro r hp hq u hu
    have a := hp u hu ⟨0, hn⟩
    have b := hq u hu ⟨0, hn⟩
    simp at a b
    exact b a)]
  rw [card_Q, card_Q]
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n
  · have h1 : (2 * m) % 2 = 0 := by omega
    have h2 : 2 * m / 2 = m := by omega
    rw [if_pos h1, h2, prod_even, prod_even]
    ring
  · have h1 : ¬ (2 * m + 1) % 2 = 0 := by omega
    have h2 : (2 * m + 1) / 2 = m := by omega
    rw [if_neg h1, h2, prod_odd, prod_odd, if_pos rfl, if_neg (by decide)]
    ring
