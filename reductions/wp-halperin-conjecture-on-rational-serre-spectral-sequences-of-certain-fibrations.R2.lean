import OMAStatements.S_wp_halperin_conjecture_on_rational_serre_spectral_sequences_of_certain_fibrations

/-!
Reduction of `wp-halperin-conjecture-on-rational-serre-spectral-sequences-of-certain-fibrations`:
1. Unconditionally discharges `n = 0` (the quotient of `ℚ` has no nonzero `ℚ`-derivations)
   and all odd drops (`Odd drop`, since every monomial in even-weight generators has even
   weighted degree, forcing `D (project (X i)) = 0` for all `i`).
2. Splits positive even drops (`Even drop`, `1 ≤ n`) into `1 ≤ n ≤ 3` (`H1`) and `4 ≤ n` (`H2`).
-/

namespace OMA.R_wp_halperin_conjecture_on_rational_serre_spectral_sequences_of_certain_fibrations_R2

/-- Meier's derivation formulation for `1 ≤ n ≤ 3` and positive even `drop`. -/
def H1 : Prop :=
  ∀ (n : ℕ), 1 ≤ n → n ≤ 3 →
    ∀ (weights : Fin n → ℕ) (relations : Fin n → MvPolynomial (Fin n) ℚ),
      (∀ i, 0 < weights i ∧ Even (weights i)) →
      (∀ i, ∃ d : ℕ, 0 < d ∧ (relations i).IsWeightedHomogeneous weights d) →
      let relationList := List.ofFn relations
      RingTheory.Sequence.IsRegular (MvPolynomial (Fin n) ℚ) relationList →
      let I := Ideal.ofList relationList
      let A := MvPolynomial (Fin n) ℚ ⧸ I
      let project := Ideal.Quotient.mk I
      ∀ (drop : ℕ), 0 < drop → Even drop →
      ∀ D : Derivation ℚ A A,
        (∀ (degree : ℕ) (p : MvPolynomial (Fin n) ℚ),
          p.IsWeightedHomogeneous weights degree →
          (degree < drop → D (project p) = 0) ∧
          (drop ≤ degree → ∃ q : MvPolynomial (Fin n) ℚ,
            q.IsWeightedHomogeneous weights (degree - drop) ∧
            D (project p) = project q)) →
        D = 0

/-- Meier's derivation formulation for `4 ≤ n` and positive even `drop`. -/
def H2 : Prop :=
  ∀ (n : ℕ), 4 ≤ n →
    ∀ (weights : Fin n → ℕ) (relations : Fin n → MvPolynomial (Fin n) ℚ),
      (∀ i, 0 < weights i ∧ Even (weights i)) →
      (∀ i, ∃ d : ℕ, 0 < d ∧ (relations i).IsWeightedHomogeneous weights d) →
      let relationList := List.ofFn relations
      RingTheory.Sequence.IsRegular (MvPolynomial (Fin n) ℚ) relationList →
      let I := Ideal.ofList relationList
      let A := MvPolynomial (Fin n) ℚ ⧸ I
      let project := Ideal.Quotient.mk I
      ∀ (drop : ℕ), 0 < drop → Even drop →
      ∀ D : Derivation ℚ A A,
        (∀ (degree : ℕ) (p : MvPolynomial (Fin n) ℚ),
          p.IsWeightedHomogeneous weights degree →
          (degree < drop → D (project p) = 0) ∧
          (drop ≤ degree → ∃ q : MvPolynomial (Fin n) ℚ,
            q.IsWeightedHomogeneous weights (degree - drop) ∧
            D (project p) = project q)) →
        D = 0

lemma weightedHomogeneous_eq_zero_of_odd {n : ℕ} {weights : Fin n → ℕ}
    (heven : ∀ i, Even (weights i)) {d : ℕ} (hodd : Odd d)
    {q : MvPolynomial (Fin n) ℚ} (hq : q.IsWeightedHomogeneous weights d) : q = 0 := by
  ext m
  by_contra hne
  have hm : Finsupp.weight weights m = d := hq (by simpa using hne)
  have hmeven : Even (Finsupp.weight weights m) := by
    rw [Finsupp.weight_apply, Finsupp.sum]
    refine Finset.even_sum _ fun i _ => ?_
    obtain ⟨k, hk⟩ := heven i
    refine ⟨m i * k, ?_⟩
    simp only [smul_eq_mul, hk]
    ring
  rw [hm] at hmeven
  exact (Nat.not_even_iff_odd.mpr hodd) hmeven

lemma derivation_eq_zero_of_gens {n : ℕ} (I : Ideal (MvPolynomial (Fin n) ℚ))
    (D : Derivation ℚ (MvPolynomial (Fin n) ℚ ⧸ I) (MvPolynomial (Fin n) ℚ ⧸ I))
    (hX : ∀ i : Fin n, D (Ideal.Quotient.mk I (MvPolynomial.X i)) = 0) : D = 0 := by
  ext a
  induction a using Quotient.inductionOn' with
  | h p =>
    change D (Ideal.Quotient.mk I p) = 0
    induction p using MvPolynomial.induction_on with
    | C c =>
      have hC : Ideal.Quotient.mk I (MvPolynomial.C c) = algebraMap ℚ (MvPolynomial (Fin n) ℚ ⧸ I) c := rfl
      rw [hC, Derivation.map_algebraMap]
    | add p q hp hq =>
      rw [map_add, map_add, hp, hq, add_zero]
    | mul_X p i hp =>
      rw [map_mul, Derivation.leibniz, hp, hX i, smul_zero, smul_zero, add_zero]

theorem main :
    H1 → H2 →
      type_of% @OMA.S_wp_halperin_conjecture_on_rational_serre_spectral_sequences_of_certain_fibrations.main := by
  intro h1 h2 n weights relations hwt hrel
  dsimp only
  intro hreg drop hdrop D hD
  by_cases hn0 : n = 0
  · subst hn0
    exact derivation_eq_zero_of_gens _ D (fun i => Fin.elim0 i)
  · by_cases hev : Even drop
    · by_cases hn3 : n ≤ 3
      · exact h1 n (by omega) hn3 weights relations hwt hrel hreg drop hdrop hev D hD
      · exact h2 n (by omega) weights relations hwt hrel hreg drop hdrop hev D hD
    · have hodd_drop : Odd drop := Nat.not_even_iff_odd.mp hev
      refine derivation_eq_zero_of_gens _ D fun i => ?_
      have hXi : (MvPolynomial.X i : MvPolynomial (Fin n) ℚ).IsWeightedHomogeneous weights (weights i) :=
        MvPolynomial.isWeightedHomogeneous_X ℚ weights i
      have hspec := hD (weights i) (MvPolynomial.X i) hXi
      by_cases hlt : weights i < drop
      · exact hspec.1 hlt
      · have hle : drop ≤ weights i := Nat.le_of_not_lt hlt
        obtain ⟨q, hqhom, hqeq⟩ := hspec.2 hle
        have hodd_sub : Odd (weights i - drop) := by
          obtain ⟨a, ha⟩ := (hwt i).2
          obtain ⟨b, hb⟩ := hodd_drop
          refine ⟨a - b - 1, ?_⟩
          omega
        have hq0 : q = 0 := weightedHomogeneous_eq_zero_of_odd (fun j => (hwt j).2) hodd_sub hqhom
        rw [hqeq, hq0, map_zero]

end OMA.R_wp_halperin_conjecture_on_rational_serre_spectral_sequences_of_certain_fibrations_R2
