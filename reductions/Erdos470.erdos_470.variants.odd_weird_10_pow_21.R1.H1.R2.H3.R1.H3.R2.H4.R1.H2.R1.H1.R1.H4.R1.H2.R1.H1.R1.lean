import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1

/-! Reduction of Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H4.R1.H2.R1.H1.R1.H4.R1.H2.R1.H1 (s224): exponent case split (3 at exponent 3 and 19 at exponent 1): each hypothesis is the parent statement with one exponent pattern fixed (exactly e, or at least e+1); the premises pass through unchanged. main is a case split on the exponents. -/

namespace OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1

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
  (closes [(3, 3, false), (7, 1, true), (11, 1, false), (19, 1, false), (59, 1, false)] 61 3 (10 ^ 21) ∧
    closes [(3, 3, false), (7, 1, true), (11, 1, false), (19, 1, false), (61, 1, false)] 63 3 (10 ^ 21) ∧
    closes [(3, 3, false), (7, 1, true), (11, 1, false), (19, 1, false), (67, 1, false)] 69 3 (10 ^ 21) ∧
    closes [(3, 3, false), (7, 1, true), (11, 1, false), (19, 1, false), (73, 1, false)] 75 3 (10 ^ 21) ∧
    closes [(3, 4, false), (7, 1, true), (11, 1, false), (19, 1, false)] 83 4 (10 ^ 21) ∧
    closes [(3, 3, true), (7, 1, true), (11, 1, false), (19, 1, false)] 91 4 (10 ^ 21) ∧
    closes [(3, 3, true), (7, 1, true), (11, 1, false), (19, 1, false), (79, 1, false)] 83 3 (10 ^ 21) ∧
    closes [(3, 5, false), (7, 1, true), (11, 1, true), (19, 1, true), (79, 1, false)] 399 3 (10 ^ 21)) →
  closes [(3, 3, true), (7, 1, true), (11, 1, false), (19, 1, true)] 53 4 (10 ^ 21)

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
  (closes [(3, 3, false), (7, 1, true), (11, 1, false), (19, 1, false), (59, 1, false)] 61 3 (10 ^ 21) ∧
    closes [(3, 3, false), (7, 1, true), (11, 1, false), (19, 1, false), (61, 1, false)] 63 3 (10 ^ 21) ∧
    closes [(3, 3, false), (7, 1, true), (11, 1, false), (19, 1, false), (67, 1, false)] 69 3 (10 ^ 21) ∧
    closes [(3, 3, false), (7, 1, true), (11, 1, false), (19, 1, false), (73, 1, false)] 75 3 (10 ^ 21) ∧
    closes [(3, 4, false), (7, 1, true), (11, 1, false), (19, 1, false)] 83 4 (10 ^ 21) ∧
    closes [(3, 3, true), (7, 1, true), (11, 1, false), (19, 1, false)] 91 4 (10 ^ 21) ∧
    closes [(3, 3, true), (7, 1, true), (11, 1, false), (19, 1, false), (79, 1, false)] 83 3 (10 ^ 21) ∧
    closes [(3, 5, false), (7, 1, true), (11, 1, true), (19, 1, true), (79, 1, false)] 399 3 (10 ^ 21)) →
  closes [(3, 3, true), (7, 1, true), (11, 1, false), (19, 2, false)] 53 4 (10 ^ 21)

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
  (closes [(3, 3, false), (7, 1, true), (11, 1, false), (19, 1, false), (59, 1, false)] 61 3 (10 ^ 21) ∧
    closes [(3, 3, false), (7, 1, true), (11, 1, false), (19, 1, false), (61, 1, false)] 63 3 (10 ^ 21) ∧
    closes [(3, 3, false), (7, 1, true), (11, 1, false), (19, 1, false), (67, 1, false)] 69 3 (10 ^ 21) ∧
    closes [(3, 3, false), (7, 1, true), (11, 1, false), (19, 1, false), (73, 1, false)] 75 3 (10 ^ 21) ∧
    closes [(3, 4, false), (7, 1, true), (11, 1, false), (19, 1, false)] 83 4 (10 ^ 21) ∧
    closes [(3, 3, true), (7, 1, true), (11, 1, false), (19, 1, false)] 91 4 (10 ^ 21) ∧
    closes [(3, 3, true), (7, 1, true), (11, 1, false), (19, 1, false), (79, 1, false)] 83 3 (10 ^ 21) ∧
    closes [(3, 5, false), (7, 1, true), (11, 1, true), (19, 1, true), (79, 1, false)] 399 3 (10 ^ 21)) →
  closes [(3, 4, false), (7, 1, true), (11, 1, false), (19, 1, true)] 53 4 (10 ^ 21)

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
  (closes [(3, 3, false), (7, 1, true), (11, 1, false), (19, 1, false), (59, 1, false)] 61 3 (10 ^ 21) ∧
    closes [(3, 3, false), (7, 1, true), (11, 1, false), (19, 1, false), (61, 1, false)] 63 3 (10 ^ 21) ∧
    closes [(3, 3, false), (7, 1, true), (11, 1, false), (19, 1, false), (67, 1, false)] 69 3 (10 ^ 21) ∧
    closes [(3, 3, false), (7, 1, true), (11, 1, false), (19, 1, false), (73, 1, false)] 75 3 (10 ^ 21) ∧
    closes [(3, 4, false), (7, 1, true), (11, 1, false), (19, 1, false)] 83 4 (10 ^ 21) ∧
    closes [(3, 3, true), (7, 1, true), (11, 1, false), (19, 1, false)] 91 4 (10 ^ 21) ∧
    closes [(3, 3, true), (7, 1, true), (11, 1, false), (19, 1, false), (79, 1, false)] 83 3 (10 ^ 21) ∧
    closes [(3, 5, false), (7, 1, true), (11, 1, true), (19, 1, true), (79, 1, false)] 399 3 (10 ^ 21)) →
  closes [(3, 4, false), (7, 1, true), (11, 1, false), (19, 2, false)] 53 4 (10 ^ 21)

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1.H1 := by
  intro h1 h2 h3 h4 hp xs ys ⟨hxs, hys, hlen⟩ hpp n hlt hW hD
  obtain ⟨x0, x1, x2, x3, rfl⟩ : ∃ x0 x1 x2 x3 : ℕ × ℕ, xs = [x0, x1, x2, x3] := by
    rcases hxs with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩⟩
    exact ⟨_, _, _, _, rfl⟩
  simp only [List.forall₂_cons, List.forall₂_nil_left_iff, and_true] at hxs
  obtain ⟨⟨hp0, he0, hl0, -⟩, g1, g2, ⟨hp3, he3, hl3, -⟩⟩ := hxs
  by_cases c0 : x0.2 = 3 <;> by_cases c3 : x3.2 = 1
  · refine h1 hp [x0, x1, x2, x3] ys ⟨?_, hys, hlen⟩ hpp hlt hW hD
    simp only [List.forall₂_cons, List.forall₂_nil_left_iff, and_true]
    exact ⟨⟨hp0, he0, by omega, fun _ => by omega⟩, g1, g2, ⟨hp3, he3, by omega, fun _ => by omega⟩⟩
  · refine h2 hp [x0, x1, x2, x3] ys ⟨?_, hys, hlen⟩ hpp hlt hW hD
    simp only [List.forall₂_cons, List.forall₂_nil_left_iff, and_true]
    exact ⟨⟨hp0, he0, by omega, fun _ => by omega⟩, g1, g2, ⟨hp3, he3, by omega, fun h => absurd h (by decide)⟩⟩
  · refine h3 hp [x0, x1, x2, x3] ys ⟨?_, hys, hlen⟩ hpp hlt hW hD
    simp only [List.forall₂_cons, List.forall₂_nil_left_iff, and_true]
    exact ⟨⟨hp0, he0, by omega, fun h => absurd h (by decide)⟩, g1, g2, ⟨hp3, he3, by omega, fun _ => by omega⟩⟩
  · refine h4 hp [x0, x1, x2, x3] ys ⟨?_, hys, hlen⟩ hpp hlt hW hD
    simp only [List.forall₂_cons, List.forall₂_nil_left_iff, and_true]
    exact ⟨⟨hp0, he0, by omega, fun h => absurd h (by decide)⟩, g1, g2, ⟨hp3, he3, by omega, fun h => absurd h (by decide)⟩⟩

end OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1
