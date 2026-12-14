import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1

namespace OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1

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
  closes [(3, 2, true), (5, 1, true), (7, 1, true)] 313 557 6 (10 ^ 21)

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
  closes [(3, 2, true), (5, 1, true), (7, 1, true)] 557 569 6 (10 ^ 21)

def H3 : Prop :=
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
  closes [(3, 2, true), (5, 1, true), (7, 1, true)] 569 587 6 (10 ^ 21)

theorem main : H1 → H2 → H3 → OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro hband1 hband2 hband3 xs ys hu hm hp n hlt hw hproper
  cases ys with
  | nil => have hlen := hm.2.2; simp at hlen
  | cons y ys =>
    rcases hm with ⟨hs, ht, hlen⟩
    by_cases h1 : y.1 < 557
    · exact hband1 xs (y :: ys) (Or.inr (by simpa using h1))
        ⟨hs, ht, hlen⟩ hp hlt hw hproper
    ·
      by_cases h2 : y.1 < 569
      · exact hband2 xs (y :: ys) (Or.inr (by simpa using h2))
          ⟨hs, ⟨Nat.le_of_not_gt h1, ht.2⟩, hlen⟩ hp hlt hw hproper
      ·
        exact hband3 xs (y :: ys) (Or.inr hu) ⟨hs, ⟨Nat.le_of_not_gt h2, ht.2⟩, hlen⟩ hp hlt hw hproper

end OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1
