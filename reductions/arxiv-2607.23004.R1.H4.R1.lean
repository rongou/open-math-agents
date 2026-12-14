import OMAReductions.R_arxiv_2607_23004_R1

-- Credit: @ogawa-tdu
-- At N=13 the bound 79 for the large members leaves room for three small members.

namespace OMA.R_arxiv_2607_23004_R1_H4_R1

open OMA.S_arxiv_2607_23004

def H1 : Prop :=
  ∀ A : Finset (Finset ℕ), IsArithInterFamily 13 A →
    (∀ S ∈ A, 4 ≤ S.card) → A.card ≤ 79

def H2 : Prop :=
  ∀ A : Finset (Finset ℕ), IsArithInterFamily 13 A →
    (¬ ∃ x : ℕ, ∀ S ∈ A, x ∈ S) →
    4 ≤ (A.filter (fun S => S.card ≤ 3)).card → A.card ≤ 82

def H3 : Prop :=
  ∀ N : ℕ, 14 ≤ N → ∀ A : Finset (Finset ℕ), IsArithInterFamily N A →
    (¬ ∃ x : ℕ, ∀ S ∈ A, x ∈ S) → A.card ≤ N.choose 2 + 1 + (N - 1) / 4

lemma hereditary {N : ℕ} {A B : Finset (Finset ℕ)}
    (hA : IsArithInterFamily N A) (hBA : B ⊆ A) : IsArithInterFamily N B :=
  ⟨fun _ h => hA.1 (hBA h), fun S hS T hT => hA.2 S (hBA hS) T (hBA hT)⟩

theorem main : H1 → H2 → H3 → OMA.R_arxiv_2607_23004_R1.H4 := by
  intro large four higher N hN A hA nonstar
  by_cases base : N = 13
  · subst N
    change A.card ≤ 82
    by_cases hsmall : 4 ≤ (A.filter (fun S => S.card ≤ 3)).card
    · exact four A hA nonstar hsmall
    have hbig := large (A.filter (fun S => ¬ S.card ≤ 3))
      (hereditary hA (Finset.filter_subset _ _))
      (fun S hs => by have hnot := (Finset.mem_filter.mp hs).2; omega)
    have hsum := Finset.card_filter_add_card_filter_not (s := A) (fun S => S.card ≤ 3)
    omega
  · exact higher N (by omega) A hA nonstar

end OMA.R_arxiv_2607_23004_R1_H4_R1
