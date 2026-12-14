import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Reduction of Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H3.R2.H3.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1 (s239): exponent case split on the exponent of 5 (exactly 1, or at least 2); each hypothesis is the parent statement with that exponent case fixed; the premises pass through unchanged. main is a case split on the exponent. Each half closes with smaller gap tables than the whole (s239). -/

namespace OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1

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
  (closes [(3, 1, true), (5, 1, true), (17, 1, false), (19, 1, false)] 29 5 (10 ^ 21) ∧
    closes [(3, 1, true), (5, 2, false), (17, 1, false), (19, 1, false), (29, 1, false)] 31 4 (10 ^ 21) ∧
    closes [(3, 1, true), (5, 2, false), (17, 1, false), (19, 1, false), (41, 1, false)] 43 4 (10 ^ 21) ∧
    closes [(3, 1, true), (5, 2, false), (17, 1, false), (19, 1, false)] 45 5 (10 ^ 21) ∧
    closes [(3, 1, true), (5, 2, false), (17, 1, false), (19, 1, false), (43, 1, false)] 49 4 (10 ^ 21)) →
  closes [(3, 1, true), (5, 1, true), (17, 1, false), (19, 1, false)] 25 5 (10 ^ 21)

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
  (closes [(3, 1, true), (5, 1, true), (17, 1, false), (19, 1, false)] 29 5 (10 ^ 21) ∧
    closes [(3, 1, true), (5, 2, false), (17, 1, false), (19, 1, false), (29, 1, false)] 31 4 (10 ^ 21) ∧
    closes [(3, 1, true), (5, 2, false), (17, 1, false), (19, 1, false), (41, 1, false)] 43 4 (10 ^ 21) ∧
    closes [(3, 1, true), (5, 2, false), (17, 1, false), (19, 1, false)] 45 5 (10 ^ 21) ∧
    closes [(3, 1, true), (5, 2, false), (17, 1, false), (19, 1, false), (43, 1, false)] 49 4 (10 ^ 21)) →
  closes [(3, 1, true), (5, 2, false), (17, 1, false), (19, 1, false)] 25 5 (10 ^ 21)

theorem main : H1 → H2 → OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 hp xs ys ⟨hxs, hys, hlen⟩ hpp n hlt hW hD
  obtain ⟨x0, x1, x2, x3, rfl⟩ : ∃ x0 x1 x2 x3 : ℕ × ℕ, xs = [x0, x1, x2, x3] := by
    rcases hxs with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩⟩
    exact ⟨_, _, _, _, rfl⟩
  simp only [List.forall₂_cons, List.forall₂_nil_left_iff, and_true] at hxs
  obtain ⟨g0, ⟨hp1, he1, hl1, -⟩, g2, g3⟩ := hxs
  rcases (by omega : x1.2 = 1 ∨ 2 ≤ x1.2) with c | c
  · refine h1 hp [x0, x1, x2, x3] ys ⟨?_, hys, hlen⟩ hpp hlt hW hD
    simp only [List.forall₂_cons, List.forall₂_nil_left_iff, and_true]
    exact ⟨g0, ⟨hp1, he1, by omega, fun _ => by omega⟩, g2, g3⟩
  · refine h2 hp [x0, x1, x2, x3] ys ⟨?_, hys, hlen⟩ hpp hlt hW hD
    simp only [List.forall₂_cons, List.forall₂_nil_left_iff, and_true]
    exact ⟨g0, ⟨hp1, he1, by omega, fun h => absurd h (by decide)⟩, g2, g3⟩

end OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
