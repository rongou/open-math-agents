import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H1_R1_H2_R1_H1_R1

/-! Split of Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H2.R2.H4.R1.H1.R1.H4.R2.H1.R1.H2.R1.H1.R1.H4 (odd weird numbers below 10^21, prefix 3^2*5*7, first new prime and its exponent as listed in each case) into 4 groups of cases, so that each group can be closed by its own kernel-checked search within the checking limits; H3 is split once more in its own reduction, and H4 holds the cases split by the reduction below it. Same statement form as the parent. -/

namespace OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H1_R1_H2_R1_H1_R1_H4_R1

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
  let c := fun (p a : ℕ) (ex : Bool) (next upper : ℕ) =>
    closes [(3, 2, true), (5, 1, true), (7, 1, true), (p, a, ex)] next upper 3 (10 ^ 21)
  c 193 1 true 195 0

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
  let c := fun (p a : ℕ) (ex : Bool) (next upper : ℕ) =>
    closes [(3, 2, true), (5, 1, true), (7, 1, true), (p, a, ex)] next upper 3 (10 ^ 21)
  c 227 2 false 229 0 ∧
    c 241 1 true 243 0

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
  let c := fun (p a : ℕ) (ex : Bool) (next upper : ℕ) =>
    closes [(3, 2, true), (5, 1, true), (7, 1, true), (p, a, ex)] next upper 3 (10 ^ 21)
  c 239 1 true 241 0 ∧
    c 271 1 false 273 0 ∧
    c 191 3 false 193 0 ∧
    c 211 3 false 213 0 ∧
    c 223 2 false 225 0

def H4 : Prop :=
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
  let c := fun (p a : ℕ) (ex : Bool) (next upper : ℕ) =>
    closes [(3, 2, true), (5, 1, true), (7, 1, true), (p, a, ex)] next upper 3 (10 ^ 21)
  c 197 1 true 199 0 ∧
    c 193 3 false 195 0 ∧
    c 313 1 false 315 339 ∧
    c 317 1 false 319 339

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H1_R1_H2_R1_H1_R1.H4 := by
  intro h1 h2 h3 h4
  obtain ⟨b2_0, b2_1⟩ := h2
  obtain ⟨b3_0, b3_1, b3_2, b3_3, b3_4⟩ := h3
  obtain ⟨b4_0, b4_1, b4_2, b4_3⟩ := h4
  dsimp only [OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H1_R1_H2_R1_H1_R1.H4]
  exact ⟨b3_4, b3_2, b2_1, h1, b3_0, b2_0, b3_1, b3_3, b4_0, b4_1, b4_2, b4_3⟩

end OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H1_R1_H2_R1_H1_R1_H4_R1
