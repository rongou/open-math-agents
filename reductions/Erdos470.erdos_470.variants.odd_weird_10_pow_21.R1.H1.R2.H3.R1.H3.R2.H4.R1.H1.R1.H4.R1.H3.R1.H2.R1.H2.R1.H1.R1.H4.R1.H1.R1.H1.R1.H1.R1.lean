import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1

/-! Split of the link Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H4.R1.H1.R1.H4.R1.H3.R1.H2.R1.H2.R1.H1.R1.H4.R1.H1.R1.H1.R1.H1 (odd weird numbers below 10^21, prefix 3^2*5*7*461^a, next prime from 463)
by the first new prime q. The premises of the link already close q = 463 and q at least 481. What is left is
q in [465, 481), that is q = 467 or q = 479. H1 is the window [465, 473) and H2 the window [473, 481), each in
the same window form as the parent reduction; each is closed in its own file by a kernel-checked search (NOTES165).
-/

namespace OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1

def H1 : Prop :=
  let closes := fun (slots : List (ℕ × ℕ × Bool)) (next upper remaining bound : ℕ) =>
    ∀ xs ys : List (ℕ × ℕ),
      (upper = 0 ∨ ∀ x ∈ ys.head?, x.1 < upper) →
      List.Forall₂ (fun s x =>
        x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧
      (ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) next) ∧ ys.length = remaining →
      ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
      let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
      n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False
  closes [(3, 2, true), (5, 1, true), (7, 1, true), (461, 1, false)] 465 473 4 (10 ^ 21)

def H2 : Prop :=
  let closes := fun (slots : List (ℕ × ℕ × Bool)) (next upper remaining bound : ℕ) =>
    ∀ xs ys : List (ℕ × ℕ),
      (upper = 0 ∨ ∀ x ∈ ys.head?, x.1 < upper) →
      List.Forall₂ (fun s x =>
        x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧
      (ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) next) ∧ ys.length = remaining →
      ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
      let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
      n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False
  closes [(3, 2, true), (5, 1, true), (7, 1, true), (461, 1, false)] 473 481 4 (10 ^ 21)

lemma forall₂_snoc {α β : Type} {R : α → β → Prop} {l1 : List α} {l2 : List β}
    (h : List.Forall₂ R l1 l2) {a : α} {b : β} (hab : R a b) :
    List.Forall₂ R (l1 ++ [a]) (l2 ++ [b]) := by
  induction h with
  | nil => exact List.Forall₂.cons hab List.Forall₂.nil
  | cons h _ ih => exact List.Forall₂.cons h ih

theorem main : H1 → H2 → OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 H _ xs ys ⟨hxs, hys, hlen⟩ hpp n hlt hW hD
  rcases ys with _ | ⟨⟨q, b⟩, ys⟩
  · simp at hlen
  have hys0 := hys
  simp only [List.foldr_cons] at hys0
  obtain ⟨hq, hq2, hqp, hqodd, hb, hrest⟩ := hys0
  by_cases h463 : q = 463
  · subst h463
    have hpp' : (∀ x : ℕ × ℕ, x ∈ xs ++ [(463, b)] ++ ys → Nat.Prime x.1) ∧
        (xs ++ [(463, b)] ++ ys).Pairwise (fun x y : ℕ × ℕ => x.1 < y.1) := by
      rw [List.append_assoc]; exact hpp
    have key := H.1 (xs ++ [(463, b)]) ys
      ⟨forall₂_snoc hxs ⟨hqp, rfl, hb, by intro h; cases h⟩, hrest, by simpa using hlen⟩ hpp'
    rw [List.append_assoc] at key
    exact key hlt hW hD
  by_cases h481 : 481 ≤ q
  · exact H.2 xs ((q, b) :: ys)
      ⟨hxs, by simp only [List.foldr_cons]; exact ⟨h481, hq2, hqp, hqodd, hb, hrest⟩, hlen⟩ hpp hlt hW hD
  have h465 : 465 ≤ q := by obtain ⟨j, hj⟩ := hqodd; omega
  by_cases h473 : q < 473
  · exact h1 xs ((q, b) :: ys) (Or.inr (by simpa using h473))
      ⟨hxs, by simp only [List.foldr_cons]; exact ⟨h465, hq2, hqp, hqodd, hb, hrest⟩, hlen⟩ hpp hlt hW hD
  · exact h2 xs ((q, b) :: ys) (Or.inr (by simpa using (show q < 481 by omega)))
      ⟨hxs, by simp only [List.foldr_cons]; exact ⟨by omega, hq2, hqp, hqodd, hb, hrest⟩, hlen⟩ hpp hlt hW hD

end OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1
