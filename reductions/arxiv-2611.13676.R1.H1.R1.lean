import OMAReductions.R_arxiv_2611_13676_R1

/-!
# Reduction of arxiv-2611.13676.R1.H1: known alphabets by projection, open alphabets stated bare

The step asks for `repetitionThreshold d ≤ asymptoticExponent u` for the fixed point `u` of the
substitution on `2 * d - 1` letters, for every `d ≥ 2`.

In the literature the bound is proved for `d = 2` (Currie, Mol, Rampersad 2020), `d = 3` (Currie,
Mol, Peltomaki 2024) and `d = 4` (Dvorakova, Mol, Pelantova, arXiv:2611.13676, Theorem 1.5). Each
proof gives a non-erasing projection `π` from the `2 * d - 1` letters to words over `d` letters
such that the image of `u` is rich and its critical exponent equals the asymptotic exponent of
`u`. For `d ≥ 5` the bound is part of Conjecture 1.1 of arXiv:2611.13676 and is open.

* `H1`: a non-erasing letter-to-word map `π` has an infinite image word of the fixed point of
  `substitution m` (the limit of the images of the iterates). This is elementary.
* `H2`: the binary case. There is a non-erasing `π` from three letters to binary words such that
  every image word of `u` is rich and its critical exponent is at most `sSup (Exponents u N)` for
  every `N`. The projection `0 ↦ 0, 1 ↦ 01, 2 ↦ 011` of Currie, Mol and Rampersad is a witness.
* `H3`: the same statement for `d = 3` and `d = 4`.
* `H4`: for `d ≥ 5` and every `N` there is a rich word over `d` letters with critical exponent at
  most `sSup (Exponents u N)`. No morphic structure is assumed here.
-/

namespace OMA.R_arxiv_2611_13676_R1_H1_R1

open OMA.S_arxiv_2611_13676

def H1 : Prop :=
  ∀ d m : ℕ, 2 ≤ m → ∀ π : ℕ → List (Fin d), (∀ i : ℕ, π i ≠ []) →
    ∃ w : ℕ → Fin d, ∀ k : ℕ,
      factor w 0 ((iterateFromZero m k).flatMap π).length = (iterateFromZero m k).flatMap π

def H2 : Prop :=
  ∀ u : ℕ → ℕ, IsSubstitutionWord 3 u →
    ∃ π : ℕ → List (Fin 2), (∀ i : ℕ, π i ≠ []) ∧
      ∀ w : ℕ → Fin 2,
        (∀ k : ℕ, factor w 0 ((iterateFromZero 3 k).flatMap π).length =
          (iterateFromZero 3 k).flatMap π) →
        IsRich w ∧ ∀ N : ℕ, criticalExponent w ≤ sSup (Exponents u N)

def H3 : Prop :=
  ∀ d : ℕ, 3 ≤ d → d ≤ 4 → ∀ u : ℕ → ℕ, IsSubstitutionWord (2 * d - 1) u →
    ∃ π : ℕ → List (Fin d), (∀ i : ℕ, π i ≠ []) ∧
      ∀ w : ℕ → Fin d,
        (∀ k : ℕ, factor w 0 ((iterateFromZero (2 * d - 1) k).flatMap π).length =
          (iterateFromZero (2 * d - 1) k).flatMap π) →
        IsRich w ∧ ∀ N : ℕ, criticalExponent w ≤ sSup (Exponents u N)

def H4 : Prop :=
  ∀ d : ℕ, 5 ≤ d → ∀ u : ℕ → ℕ, IsSubstitutionWord (2 * d - 1) u →
    ∀ N : ℕ, ∃ w : ℕ → Fin d, IsRich w ∧ criticalExponent w ≤ sSup (Exponents u N)

theorem main : H1 → H2 → H3 → H4 → OMA.R_arxiv_2611_13676_R1.H1 := by
  intro h1 h2 h3 h4 d hd u hu
  unfold asymptoticExponent
  split_ifs with htop
  · exact le_top
  · refine le_iInf fun N => ?_
    rcases Nat.lt_or_ge d 5 with hd5 | hd5
    · have key : ∃ π : ℕ → List (Fin d), (∀ i : ℕ, π i ≠ []) ∧
          ∀ w : ℕ → Fin d,
            (∀ k : ℕ, factor w 0 ((iterateFromZero (2 * d - 1) k).flatMap π).length =
              (iterateFromZero (2 * d - 1) k).flatMap π) →
            IsRich w ∧ ∀ N : ℕ, criticalExponent w ≤ sSup (Exponents u N) := by
        rcases Nat.lt_or_ge d 3 with hd3 | hd3
        · obtain rfl : d = 2 := by omega
          exact h2 u hu
        · exact h3 d hd3 (by omega) u hu
      obtain ⟨π, hπ, hw⟩ := key
      obtain ⟨w, hwk⟩ := h1 d (2 * d - 1) (by omega) π hπ
      obtain ⟨hrich, hexp⟩ := hw w hwk
      have hRT : repetitionThreshold d ≤ criticalExponent w := sInf_le ⟨w, hrich, rfl⟩
      exact hRT.trans (hexp N)
    · obtain ⟨w, hrich, hexp⟩ := h4 d hd5 u hu N
      have hRT : repetitionThreshold d ≤ criticalExponent w := sInf_le ⟨w, hrich, rfl⟩
      exact hRT.trans hexp

end OMA.R_arxiv_2611_13676_R1_H1_R1
