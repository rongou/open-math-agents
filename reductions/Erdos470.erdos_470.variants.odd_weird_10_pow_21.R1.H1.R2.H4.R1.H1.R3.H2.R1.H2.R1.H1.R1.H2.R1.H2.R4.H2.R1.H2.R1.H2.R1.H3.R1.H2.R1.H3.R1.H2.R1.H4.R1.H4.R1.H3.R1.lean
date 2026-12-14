import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1

namespace OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H3_R1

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
  let shared : List (ℕ × ℕ × Bool) := [(3, 1, true), (5, 1, true), (13, 1, true), (19, 1, true), (23, 1, true), (31, 1, false), (47, 1, false)]
  (closes (shared ++ [(709, 1, false)]) 711 2 (10 ^ 21) ∧
    closes (shared ++ [(719, 1, false)]) 721 2 (10 ^ 21) ∧
    closes (shared ++ [(733, 1, false)]) 735 2 (10 ^ 21) ∧
    closes (shared ++ [(739, 1, false)]) 741 2 (10 ^ 21) ∧
    closes (shared ++ [(757, 1, false)]) 759 2 (10 ^ 21) ∧
    closes (shared ++ [(761, 1, false)]) 763 2 (10 ^ 21) ∧
    closes (shared ++ [(769, 1, false)]) 771 2 (10 ^ 21) ∧
    closes (shared ++ [(773, 1, false)]) 775 2 (10 ^ 21) ∧
    closes (shared ++ [(787, 1, false)]) 789 2 (10 ^ 21) ∧
    closes shared 861 3 (10 ^ 21)) →
  closes [(3, 1, true), (5, 1, true), (13, 1, true), (19, 1, true), (23, 1, true), (31, 1, false), (47, 1, false)] 693 3 (10 ^ 21)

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
  closes [(3, 1, true), (5, 1, true), (13, 1, true), (19, 1, true), (23, 1, true), (31, 1, false), (47, 1, false), (709, 1, false)] 711 2 (10 ^ 21) ∧
    closes [(3, 1, true), (5, 1, true), (13, 1, true), (19, 1, true), (23, 1, true), (31, 1, false), (47, 1, false), (719, 1, false)] 721 2 (10 ^ 21) ∧
    closes [(3, 1, true), (5, 1, true), (13, 1, true), (19, 1, true), (23, 1, true), (31, 1, false), (47, 1, false), (733, 1, false)] 735 2 (10 ^ 21) ∧
    closes [(3, 1, true), (5, 1, true), (13, 1, true), (19, 1, true), (23, 1, true), (31, 1, false), (47, 1, false), (739, 1, false)] 741 2 (10 ^ 21)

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
  closes [(3, 1, true), (5, 1, true), (13, 1, true), (19, 1, true), (23, 1, true), (31, 1, false), (47, 1, false), (757, 1, false)] 759 2 (10 ^ 21) ∧
    closes [(3, 1, true), (5, 1, true), (13, 1, true), (19, 1, true), (23, 1, true), (31, 1, false), (47, 1, false), (761, 1, false)] 763 2 (10 ^ 21) ∧
    closes [(3, 1, true), (5, 1, true), (13, 1, true), (19, 1, true), (23, 1, true), (31, 1, false), (47, 1, false), (769, 1, false)] 771 2 (10 ^ 21)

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
  closes [(3, 1, true), (5, 1, true), (13, 1, true), (19, 1, true), (23, 1, true), (31, 1, false), (47, 1, false), (773, 1, false)] 775 2 (10 ^ 21) ∧
    closes [(3, 1, true), (5, 1, true), (13, 1, true), (19, 1, true), (23, 1, true), (31, 1, false), (47, 1, false), (787, 1, false)] 789 2 (10 ^ 21) ∧
    closes [(3, 1, true), (5, 1, true), (13, 1, true), (19, 1, true), (23, 1, true), (31, 1, false), (47, 1, false)] 861 3 (10 ^ 21)

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1.H3 := by
  intro connective h1 h2 h3
  rcases h1 with ⟨h1part1, h1part2, h1part3, h1part4⟩
  rcases h2 with ⟨h2part1, h2part2, h2part3⟩
  rcases h3 with ⟨h3part1, h3part2, h3part3⟩
  exact connective ⟨h1part1, h1part2, h1part3, h1part4, h2part1, h2part2, h2part3, h3part1, h3part2, h3part3⟩

end OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H3_R1
