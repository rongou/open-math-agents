import OMAReductions.R_oeis_a398229_R2

namespace OMA.R_oeis_a398229_R2_H1_R1

open Polynomial OMA.S_oeis_a398229

/-- The remainder against every short multiplier must be large enough. -/
private def Good (s b : (ZMod 2)[X]) : Prop :=
  s.Monic ∧ b ≠ 0 ∧ b.natDegree < s.natDegree ∧ IsCoprime s b ∧
    ∀ g : (ZMod 2)[X], g ≠ 0 → g.natDegree < s.natDegree →
      s.natDegree ≤ g.natDegree + (g * b %ₘ s).natDegree + 2

private theorem gap {s b : (ZMod 2)[X]} (h : Good s b) :
    s.natDegree ≤ b.natDegree + 2 := by
  have ht := h.2.2.1
  have low : degree b < degree s := degree_lt_degree ht
  have h1 := h.2.2.2.2 1 one_ne_zero (by rw [natDegree_one]; omega)
  simpa only [one_mul, natDegree_one, zero_add, (modByMonic_eq_self_iff h.1).mpr low] using h1

/-- Arithmetic existence, with no list or continued fraction in the statement. -/
def H1 : Prop :=
  ∀ s : (ZMod 2)[X], s.Monic → Squarefree s → 3 ≤ s.natDegree →
    ∃ b : (ZMod 2)[X], Good s b

/-- One Euclidean step preserves the bound unless the denominator is one. -/
def H2 : Prop :=
  ∀ s b : (ZMod 2)[X], Good s b → b ≠ 1 →
    ∃ q r : (ZMod 2)[X], s = q * b + r ∧ q.natDegree + b.natDegree = s.natDegree ∧ Good b r

theorem main : H1 → H2 → OMA.R_oeis_a398229_R2.H1 := by
  intro supply step
  have build (s b : (ZMod 2)[X]) (h : Good s b) :
      ∃ u : List (ZMod 2)[X], (∀ q ∈ u, q.natDegree = 1 ∨ q.natDegree = 2) ∧
        aux u = (s, b) := by
    induction hd : s.natDegree using Nat.strong_induction_on generalizing s b with
    | h n ih =>
      have lt := h.2.2.1
      have le := gap h
      by_cases last : b = 1
      · subst b
        rw [natDegree_one] at lt le
        refine ⟨[s], ?_, by simp [aux]⟩
        intro q hq
        have eq : q = s := by simpa using hq
        rw [eq]
        omega
      · obtain ⟨q, r, he, hdeg, nextPair⟩ := step s b h last
        obtain ⟨u, hu, hau⟩ := ih b.natDegree (by omega) b r nextPair rfl
        refine ⟨q :: u, ?_, ?_⟩
        · intro f hf
          rcases List.mem_cons.mp hf with rfl | hf
          · omega
          · exact hu f hf
        · simp only [aux, hau, he]
  intro s hs hf hd
  obtain ⟨b, hb⟩ := supply s hs hf hd
  obtain ⟨u, hu, ha⟩ := build s b hb
  exact ⟨u, hu, by simp [cont, ha]⟩

end OMA.R_oeis_a398229_R2_H1_R1
