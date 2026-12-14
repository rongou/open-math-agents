import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1

/-! Reduction of Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H4.R1.H1.R3.H2.R1.H3.R1.H3.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1 (s239): split on the first prime after the listed ones. For each first prime 23, 29, a hypothesis states the parent claim with that prime added to the list at exponent at least 1 (next prime two more, one fewer prime left); the last hypothesis is the parent statement with these cases added to its premises. main feeds the first ones into the last. Peel of an open link (or its sub-case): the first later prime is 23, 29, or (last hypothesis) none of these, with those cases as premises (s239). -/

namespace OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1

def H1 : Prop :=
  let closes := fun (slots : List (ℕ × ℕ × Bool)) (next remaining bound : ℕ) =>
    ∀ xs ys : List (ℕ × ℕ),
      List.Forall₂ (fun s x =>
        x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧
      (ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) next) ∧ ys.length = remaining →
      ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
      let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
      n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False
  (closes [(3, 2, true), (7, 1, false), (17, 1, false)] 29 7 (10 ^ 21) ∧
    closes [(3, 3, false), (7, 1, false), (17, 1, false), (29, 1, false)] 31 6 (10 ^ 21) ∧
    closes [(3, 3, false), (7, 1, false), (17, 1, false)] 33 7 (10 ^ 21) ∧
    closes [(3, 3, false), (7, 1, false), (17, 1, false), (31, 1, false)] 45 6 (10 ^ 21) ∧
    closes [(3, 3, false), (7, 1, false), (17, 2, true), (31, 1, false), (43, 1, false)] 49 5 (10 ^ 21) ∧
    closes [(3, 3, false), (7, 1, false), (17, 2, true), (31, 1, false), (37, 1, false)] 41 5 (10 ^ 21) ∧
    closes [(3, 2, true), (7, 1, false), (17, 1, false), (23, 1, false)] 29 6 (10 ^ 21) ∧
    closes [(3, 3, false), (7, 1, false), (17, 1, false), (23, 1, false)] 31 6 (10 ^ 21) ∧
    closes [(3, 3, false), (7, 1, true), (17, 2, true), (23, 1, false), (29, 1, false)] 61 5 (10 ^ 21)) →
  closes [(3, 2, false), (7, 1, false), (17, 1, false), (23, 1, false)] 25 6 (10 ^ 21)

def H2 : Prop :=
  let closes := fun (slots : List (ℕ × ℕ × Bool)) (next remaining bound : ℕ) =>
    ∀ xs ys : List (ℕ × ℕ),
      List.Forall₂ (fun s x =>
        x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧
      (ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) next) ∧ ys.length = remaining →
      ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
      let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
      n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False
  (closes [(3, 2, true), (7, 1, false), (17, 1, false)] 29 7 (10 ^ 21) ∧
    closes [(3, 3, false), (7, 1, false), (17, 1, false), (29, 1, false)] 31 6 (10 ^ 21) ∧
    closes [(3, 3, false), (7, 1, false), (17, 1, false)] 33 7 (10 ^ 21) ∧
    closes [(3, 3, false), (7, 1, false), (17, 1, false), (31, 1, false)] 45 6 (10 ^ 21) ∧
    closes [(3, 3, false), (7, 1, false), (17, 2, true), (31, 1, false), (43, 1, false)] 49 5 (10 ^ 21) ∧
    closes [(3, 3, false), (7, 1, false), (17, 2, true), (31, 1, false), (37, 1, false)] 41 5 (10 ^ 21) ∧
    closes [(3, 2, true), (7, 1, false), (17, 1, false), (23, 1, false)] 29 6 (10 ^ 21) ∧
    closes [(3, 3, false), (7, 1, false), (17, 1, false), (23, 1, false)] 31 6 (10 ^ 21) ∧
    closes [(3, 3, false), (7, 1, true), (17, 2, true), (23, 1, false), (29, 1, false)] 61 5 (10 ^ 21)) →
  closes [(3, 2, false), (7, 1, false), (17, 1, false), (29, 1, false)] 31 6 (10 ^ 21)

def H3 : Prop :=
  let closes := fun (slots : List (ℕ × ℕ × Bool)) (next remaining bound : ℕ) =>
    ∀ xs ys : List (ℕ × ℕ),
      List.Forall₂ (fun s x =>
        x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧
      (ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) next) ∧ ys.length = remaining →
      ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
      let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
      n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False
  (closes [(3, 2, true), (7, 1, false), (17, 1, false)] 29 7 (10 ^ 21) ∧
    closes [(3, 3, false), (7, 1, false), (17, 1, false), (29, 1, false)] 31 6 (10 ^ 21) ∧
    closes [(3, 3, false), (7, 1, false), (17, 1, false)] 33 7 (10 ^ 21) ∧
    closes [(3, 3, false), (7, 1, false), (17, 1, false), (31, 1, false)] 45 6 (10 ^ 21) ∧
    closes [(3, 3, false), (7, 1, false), (17, 2, true), (31, 1, false), (43, 1, false)] 49 5 (10 ^ 21) ∧
    closes [(3, 3, false), (7, 1, false), (17, 2, true), (31, 1, false), (37, 1, false)] 41 5 (10 ^ 21) ∧
    closes [(3, 2, true), (7, 1, false), (17, 1, false), (23, 1, false)] 29 6 (10 ^ 21) ∧
    closes [(3, 3, false), (7, 1, false), (17, 1, false), (23, 1, false)] 31 6 (10 ^ 21) ∧
    closes [(3, 3, false), (7, 1, true), (17, 2, true), (23, 1, false), (29, 1, false)] 61 5 (10 ^ 21) ∧
    closes [(3, 2, false), (7, 1, false), (17, 1, false), (23, 1, false)] 25 6 (10 ^ 21) ∧
    closes [(3, 2, false), (7, 1, false), (17, 1, false), (29, 1, false)] 31 6 (10 ^ 21)) →
  closes [(3, 2, false), (7, 1, false), (17, 1, false)] 21 7 (10 ^ 21)

theorem main : H1 → H2 → H3 → OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 h3 hp
  obtain ⟨p0, p1, p2, p3, p4, p5, p6, p7, p8⟩ := hp
  exact h3 ⟨p0, p1, p2, p3, p4, p5, p6, p7, p8, h1 ⟨p0, p1, p2, p3, p4, p5, p6, p7, p8⟩, h2 ⟨p0, p1, p2, p3, p4, p5, p6, p7, p8⟩⟩

end OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1
