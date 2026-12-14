import OMAStatements.S_opg_complexity_of_the_h_factor_problem
import Mathlib.Data.Rat.Floor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
Reduction R1 for the dense `H`-factor NP-hardness problem (Kühn–Osthus Theorem 3.1,
`opg-complexity-of-the-h-factor-problem`).

In `main`, we prove:
* `denseFactorNPHard_anti`: `DenseFactorNPHard H c` is antitone in the minimum-degree
  fraction `c`, so by density of `ℚ` in `ℝ` (`exists_rat_btwn`), it suffices to prove
  NP-hardness for *rational* fractions `q : ℚ`.
* `criticalChromaticNumber_ones`: when every part has size `1`, the critical chromatic number
  simplifies exactly to `r + 2`, so the threshold `1 - (criticalChromaticNumber size)⁻¹`
  equals `(r + 1) / (r + 2)`.
* `hasFactor_of_iso` and `denseFactorNPHard_of_iso`: the complete
  `(r + 2)`-partite graph with parts of size `1` is isomorphic to the complete graph
  `⊤ : SimpleGraph (Fin (r + 2))`, preserving `HasFactor` and `DenseFactorNPHard`.

This reduces `opg-complexity-of-the-h-factor-problem` to rational minimum-degree fractions
`q : ℚ` split into two distinct structural classes:
* `H1`: clique factors `K_{r + 2}` (`1 ≤ r`) for `0 < q < (r + 1) / (r + 2)`;
* `H2`: non-clique complete multipartite factors (`2 ≤ size 1`) for
  `0 < (q : ℝ) < 1 - (criticalChromaticNumber size)⁻¹`.
-/

namespace OMA.R_opg_complexity_of_the_h_factor_problem_R1

open scoped BigOperators
open OMA.S_opg_complexity_of_the_h_factor_problem

def H1 : Prop :=
  ∀ r : ℕ, 1 ≤ r →
    ∀ q : ℚ, 0 < q → (q : ℝ) < ((r : ℝ) + 1) / ((r : ℝ) + 2) →
      DenseFactorNPHard (⊤ : SimpleGraph (Fin (r + 2))) (q : ℝ)

def H2 : Prop :=
  ∀ (r : ℕ) (size : Fin (r + 2) → ℕ),
    (∀ i, 0 < size i) → Monotone size → 2 ≤ size 1 →
    ∀ q : ℚ, 0 < q → (q : ℝ) < 1 - (criticalChromaticNumber size)⁻¹ →
      DenseFactorNPHard
        (SimpleGraph.completeMultipartiteGraph fun i : Fin (r + 2) => Fin (size i)) (q : ℝ)

lemma denseFactorNPHard_anti {V : Type} {H : SimpleGraph V} {c₁ c₂ : ℝ}
    (hle : c₁ ≤ c₂) (h : DenseFactorNPHard H c₂) : DenseFactorNPHard H c₁ := by
  obtain ⟨reduce, hpoly, hprop⟩ := h
  refine ⟨reduce, hpoly, fun formula => ?_⟩
  obtain ⟨hpos, hdeg, hiff⟩ := hprop formula
  refine ⟨hpos, fun v => ?_, hiff⟩
  exact le_trans (mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg _)) (hdeg v)

lemma hasFactor_of_iso {V W : Type} {H₁ : SimpleGraph V} {H₂ : SimpleGraph W}
    (e : H₁ ≃g H₂) (G : GraphInput) : HasFactor H₁ G ↔ HasFactor H₂ G := by
  constructor
  · rintro ⟨t, label, hadj⟩
    refine ⟨t, (Equiv.prodCongr (Equiv.refl (Fin t)) e.symm.toEquiv).trans label, ?_⟩
    intro j u v huv
    exact hadj j (e.symm u) (e.symm v) (e.symm.map_rel_iff.mpr huv)
  · rintro ⟨t, label, hadj⟩
    refine ⟨t, (Equiv.prodCongr (Equiv.refl (Fin t)) e.toEquiv).trans label, ?_⟩
    intro j u v huv
    exact hadj j (e u) (e v) (e.map_rel_iff.mpr huv)

lemma denseFactorNPHard_of_iso {V W : Type} {H₁ : SimpleGraph V} {H₂ : SimpleGraph W}
    (e : H₁ ≃g H₂) {c : ℝ} (h : DenseFactorNPHard H₁ c) : DenseFactorNPHard H₂ c := by
  obtain ⟨reduce, hpoly, hprop⟩ := h
  refine ⟨reduce, hpoly, fun formula => ?_⟩
  obtain ⟨hpos, hdeg, hiff⟩ := hprop formula
  exact ⟨hpos, hdeg, hiff.trans (hasFactor_of_iso e (reduce formula))⟩

lemma criticalChromaticNumber_ones (r : ℕ) (size : Fin (r + 2) → ℕ) (h1 : ∀ i, size i = 1) :
    1 - (criticalChromaticNumber size)⁻¹ = ((r : ℝ) + 1) / ((r : ℝ) + 2) := by
  have hsum : (∑ i : Fin (r + 2), size i) = r + 2 := by
    simp [h1]
  have h0 : size 0 = 1 := h1 0
  unfold criticalChromaticNumber
  simp only [hsum, h0, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
  have hr1 : ((r : ℝ) + 1) ≠ 0 := by positivity
  have hr2 : ((r : ℝ) + 2) ≠ 0 := by positivity
  field_simp [hr1, hr2]
  ring

lemma completeMultipartite_ones_iso (r : ℕ) (size : Fin (r + 2) → ℕ) (h1 : ∀ i, size i = 1) :
    Nonempty ((⊤ : SimpleGraph (Fin (r + 2))) ≃g
      SimpleGraph.completeMultipartiteGraph (fun i : Fin (r + 2) => Fin (size i))) := by
  refine ⟨{
    toFun := fun i => ⟨i, ⟨0, by rw [h1 i]; omega⟩⟩
    invFun := fun x => x.1
    left_inv := fun _ => rfl
    right_inv := fun ⟨i, j⟩ => by
      have hj : j = ⟨0, by rw [h1 i]; omega⟩ := by
        apply Fin.ext
        have hlt : j.val < 1 := j.isLt.trans_le (h1 i).le
        change j.val = 0
        omega
      subst j
      rfl
    map_rel_iff' := fun {a b} => by
      simp [SimpleGraph.completeMultipartiteGraph]
  }⟩

theorem main : H1 → H2 → type_of% @OMA.S_opg_complexity_of_the_h_factor_problem.main := by
  intro h1 h2 r size hpos hmono hcase c hc_pos hc_lt
  obtain ⟨q, hcq, hq_lt⟩ := exists_rat_btwn hc_lt
  have hq_pos : 0 < q := by
    have : (0 : ℝ) < (q : ℝ) := lt_trans hc_pos hcq
    exact_mod_cast this
  apply denseFactorNPHard_anti (le_of_lt hcq)
  rcases hcase with ⟨hr1, hones⟩ | hsz1
  · rw [criticalChromaticNumber_ones r size hones] at hq_lt
    obtain ⟨e⟩ := completeMultipartite_ones_iso r size hones
    exact denseFactorNPHard_of_iso e (h1 r hr1 q hq_pos hq_lt)
  · exact h2 r size hpos hmono hsz1 q hq_pos hq_lt

end OMA.R_opg_complexity_of_the_h_factor_problem_R1
