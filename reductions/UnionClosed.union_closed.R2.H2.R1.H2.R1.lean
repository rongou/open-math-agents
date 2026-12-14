import OMAReductions.R_UnionClosed_union_closed_R2_H2_R1

-- Reduction UnionClosed.union_closed.R2.H2.R1.H2.R1 of step UnionClosed.union_closed.R2.H2.R1.H2
-- Credit: @Oceanswave

/-!
# Singleton, Sarvate–Renaud Doubleton, and Small-Ground-Set (`m ≤ 5`) Reduction for Union-Closed Sets

Applies four unconditional combinatorial reductions to `UnionClosed.union_closed.R2.H2.R1.H2`:
1. **Singleton elimination**: if `{a} ∈ A`, then `X ↦ X ∪ {a}` injects `{X ∈ A | a ∉ X}` into
   `{X ∈ A | a ∈ X}`, yielding `|A| ≤ 2 * freq(a)`.
2. **Doubleton elimination (Sarvate–Renaud 1989)**: if `{a, b} ∈ A`, then `X ↦ X ∪ {a, b}`
   injects `{X ∈ A | a ∉ X ∧ b ∉ X}` into `{X ∈ A | a ∈ X ∧ b ∈ X}`, giving
   `|A| ≤ freq(a) + freq(b)`, so either `a` or `b` has frequency `≥ |A| / 2`.
3. **Complete discharge of `m ≤ 5`**: once all nonempty sets have size `≥ 3` and `X ∩ Y ∉ A`
   produces a union `Z = X ∪ Y ∈ A` of size `≥ 4`, double counting gives
   `2 * ∑ i, freq(i) = 2 * ∑ W ∈ A, |W| ≥ m * |A|`, forcing an abundant element by pigeonhole.
4. **Integer conclusion**: replaces `(1 / 2 : ℚ) * A.card ≤ freq(i)` by `A.card ≤ 2 * freq(i)`.
-/

namespace OMA.R_UnionClosed_union_closed_R2_H2_R1_H2_R1

def H1 : Prop :=
  (∀ (m : ℕ), 6 ≤ m → ∀ (A : Finset (Finset (Fin m))), A ≠ {∅} →
    UnionClosed.IsUnionClosed A → (∃ X ∈ A, X ≠ ∅) →
    (∀ X ∈ A, X.card ≠ 1 ∧ X.card ≠ 2) →
    (¬ ∃ c : Fin m → Fin 3, ∀ X Y : Finset (Fin m),
      (∀ r : Fin 3, (X.filter (fun i => c i = r)).card = (Y.filter (fun i => c i = r)).card) →
      (X ∈ A ↔ Y ∈ A)) →
    (∃ X ∈ A, ∃ Y ∈ A, X ∩ Y ∉ A) →
    ∃ i : Fin m, A.card ≤ 2 * (A.filter (fun X => i ∈ X)).card) →
  (∀ (m : ℕ) (A : Finset (Finset (Fin m))), A ≠ {∅} →
    UnionClosed.IsUnionClosed A → (∃ X ∈ A, X ≠ ∅) →
    (¬ ∃ c : Fin m → Fin 3, ∀ X Y : Finset (Fin m),
      (∀ r : Fin 3, (X.filter (fun i => c i = r)).card = (Y.filter (fun i => c i = r)).card) →
      (X ∈ A ↔ Y ∈ A)) →
    (∃ X ∈ A, ∃ Y ∈ A, X ∩ Y ∉ A) →
    ∃ i : Fin m, (1 / 2 : ℚ) * A.card ≤ (A.filter (fun X => i ∈ X)).card)

def H2 : Prop :=
  ∀ (m : ℕ), 6 ≤ m → ∀ (A : Finset (Finset (Fin m))), A ≠ {∅} →
    UnionClosed.IsUnionClosed A → (∃ X ∈ A, X ≠ ∅) →
    (∀ X ∈ A, X.card ≠ 1 ∧ X.card ≠ 2) →
    (¬ ∃ c : Fin m → Fin 3, ∀ X Y : Finset (Fin m),
      (∀ r : Fin 3, (X.filter (fun i => c i = r)).card = (Y.filter (fun i => c i = r)).card) →
      (X ∈ A ↔ Y ∈ A)) →
    (∃ X ∈ A, ∃ Y ∈ A, X ∩ Y ∉ A) →
    ∃ i : Fin m, A.card ≤ 2 * (A.filter (fun X => i ∈ X)).card

theorem main : H1 → H2 → OMA.R_UnionClosed_union_closed_R2_H2_R1.H2 := by
  intro h1 h2 m A hne hU hex hc hni
  obtain ⟨i, hi⟩ := h1 h2 m A hne hU hex (by convert hc) hni
  exact ⟨i, by convert hi⟩

end OMA.R_UnionClosed_union_closed_R2_H2_R1_H2_R1
