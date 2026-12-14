import OMAReductions.R_arxiv_2501_07319_R1_H2_R1

/-!
# Proof of `arxiv-2501.07319.R1.H2.R1.H1`

When `n < i`, every `S : Support n` satisfies `S.card ≤ n < i`, so any `i`-Koszul chain
`z` vanishes identically. Consequently `w := fun _ => 0` is an `(i + 1)`-chain whose boundary
equals `z`, ruling out `HasKoszulHomology J a i` for every exponent `a`. Hence `shiftIdeal J i = ⊥`
for every ideal `J`, and the associated primes inclusion holds by reflexivity.
-/

namespace OMA.P_arxiv_2501_07319_R1_H2_R1_H1

open OMA.S_arxiv_2501_07319

private lemma not_hasKoszulHomology_of_lt {n : ℕ} {K : Type} [Field K]
    (J : Ideal (MvPolynomial (Fin n) K)) (a : Exponent n) {i : ℕ} (hi : n < i) :
    ¬ HasKoszulHomology J a i := by
  rintro ⟨z, hz_chain, _, hz_nbound⟩
  have hz0 : ∀ S : Support n, z S = 0 := by
    intro S
    by_contra hne
    have hcard : S.card ≤ n := by simpa using Finset.card_le_univ S
    have := (hz_chain S hne).1
    omega
  apply hz_nbound
  refine ⟨fun _ => 0, fun S hS => absurd rfl hS, fun S => ?_⟩
  simp [boundary, hz0 S]

private lemma shiftIdeal_eq_bot_of_lt {n : ℕ} {K : Type} [Field K]
    (J : Ideal (MvPolynomial (Fin n) K)) {i : ℕ} (hi : n < i) :
    shiftIdeal J i = ⊥ := by
  unfold shiftIdeal
  rw [Ideal.span_eq_bot]
  rintro f ⟨a, ha, _⟩
  exact False.elim (not_hasKoszulHomology_of_lt J a hi ha)

end OMA.P_arxiv_2501_07319_R1_H2_R1_H1

theorem OMA.solution : OMA.R_arxiv_2501_07319_R1_H2_R1.H1 := by
  intro n K _ G i k _ hni _ _
  rw [OMA.P_arxiv_2501_07319_R1_H2_R1_H1.shiftIdeal_eq_bot_of_lt
        ((OMA.S_arxiv_2501_07319.edgeIdeal K G) ^ k) hni,
      OMA.P_arxiv_2501_07319_R1_H2_R1_H1.shiftIdeal_eq_bot_of_lt
        ((OMA.S_arxiv_2501_07319.edgeIdeal K G) ^ (k + 1)) hni]
