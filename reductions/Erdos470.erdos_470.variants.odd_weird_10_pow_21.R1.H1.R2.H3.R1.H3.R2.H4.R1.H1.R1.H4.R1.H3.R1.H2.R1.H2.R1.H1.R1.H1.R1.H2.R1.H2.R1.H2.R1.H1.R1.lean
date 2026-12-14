import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1

namespace OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1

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
  (closes [(3, 2, true), (5, 1, true), (7, 1, true), (337, 1, false), (353, 1, false)] 355 3 (10 ^ 21) ∧
    closes [(3, 2, true), (5, 1, true), (7, 1, true), (337, 1, false)] 361 4 (10 ^ 21) ∧
    closes [(3, 2, true), (5, 1, true), (7, 1, true), (337, 1, false), (359, 1, false)] 375 3 (10 ^ 21) ∧
    closes [(3, 2, true), (5, 1, true), (7, 1, true), (337, 1, true), (359, 1, false), (373, 1, false)] 871 2 (10 ^ 21) ∧
    closes [(3, 2, true), (5, 1, true), (7, 1, true), (337, 1, true), (359, 1, false), (367, 1, false)] 907 2 (10 ^ 21) ∧
    closes [(3, 2, true), (5, 1, true), (7, 1, true), (337, 1, false), (349, 1, false), (353, 1, false)] 355 2 (10 ^ 21) ∧
    closes [(3, 2, true), (5, 1, true), (7, 1, true), (337, 1, false), (349, 1, false), (359, 1, false)] 361 2 (10 ^ 21) ∧
    closes [(3, 2, true), (5, 1, true), (7, 1, true), (337, 1, false), (349, 1, false)] 375 3 (10 ^ 21) ∧
    closes [(3, 2, true), (5, 1, true), (7, 1, true), (337, 1, true), (349, 1, false), (373, 1, false)] 937 2 (10 ^ 21) ∧
    closes [(3, 2, true), (5, 1, true), (7, 1, true), (337, 1, true), (349, 1, false), (367, 1, false)] 977 2 (10 ^ 21)) →
  closes [(3, 2, true), (5, 1, true), (7, 1, true), (337, 1, false)] 349 4 (10 ^ 21)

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
  closes [(3, 2, true), (5, 1, true), (7, 1, true), (337, 1, false), (353, 1, false)] 355 3 (10 ^ 21) ∧
    closes [(3, 2, true), (5, 1, true), (7, 1, true), (337, 1, false)] 361 4 (10 ^ 21) ∧
    closes [(3, 2, true), (5, 1, true), (7, 1, true), (337, 1, false), (359, 1, false)] 375 3 (10 ^ 21) ∧
    closes [(3, 2, true), (5, 1, true), (7, 1, true), (337, 1, true), (359, 1, false), (373, 1, false)] 871 2 (10 ^ 21)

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
  closes [(3, 2, true), (5, 1, true), (7, 1, true), (337, 1, true), (359, 1, false), (367, 1, false)] 907 2 (10 ^ 21) ∧
    closes [(3, 2, true), (5, 1, true), (7, 1, true), (337, 1, false), (349, 1, false), (353, 1, false)] 355 2 (10 ^ 21) ∧
    closes [(3, 2, true), (5, 1, true), (7, 1, true), (337, 1, false), (349, 1, false), (359, 1, false)] 361 2 (10 ^ 21)

def H4 : Prop :=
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
  closes [(3, 2, true), (5, 1, true), (7, 1, true), (337, 1, false), (349, 1, false)] 375 3 (10 ^ 21) ∧
    closes [(3, 2, true), (5, 1, true), (7, 1, true), (337, 1, true), (349, 1, false), (373, 1, false)] 937 2 (10 ^ 21) ∧
    closes [(3, 2, true), (5, 1, true), (7, 1, true), (337, 1, true), (349, 1, false), (367, 1, false)] 977 2 (10 ^ 21)

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro connective h1 h2 h3
  rcases h1 with ⟨h1part1, h1part2, h1part3, h1part4⟩
  rcases h2 with ⟨h2part1, h2part2, h2part3⟩
  rcases h3 with ⟨h3part1, h3part2, h3part3⟩
  exact connective ⟨h1part1, h1part2, h1part3, h1part4, h2part1, h2part2, h2part3, h3part1, h3part2, h3part3⟩

end OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
