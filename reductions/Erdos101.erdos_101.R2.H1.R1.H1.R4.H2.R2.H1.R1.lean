import OMAReductions.R_Erdos101_erdos_101_R2_H1_R1_H1_R4_H2_R2

namespace OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R4_H2_R2_H1_R1

open EuclideanGeometry MvPolynomial
open scoped Classical

def H1 : Prop :=
  ∀ d : ℕ, ∀ η : ℝ, 0 < η → ∃ N : ℕ,
    ∀ W : Finset ℝ², N ≤ W.card → NonCollinearFor 5 (W : Set ℝ²) →
    ∀ F : MvPolynomial (Fin 2) ℝ, (¬ ∃ G H : MvPolynomial (Fin 2) ℝ, F = G * H ∧
      G.totalDegree < F.totalDegree ∧ H.totalDegree < F.totalDegree) → F ≠ 0 → F.totalDegree ≤ d →
    ∀ A : Finset (AffineSubspace ℝ ℝ²),
      (∀ L ∈ A, L ∈ linesWithPointsFor 4 (W : Set ℝ²) ∧
        4 ≤ (W.filter (fun p => p ∈ L ∧ eval (fun i => p i) F = 0)).card) →
      (A.card : ℝ) ≤ η * (W.card : ℝ) ^ 2

def H2 : Prop :=
  ∀ d : ℕ, ∀ η : ℝ, 0 < η → ∃ N : ℕ,
    ∀ W : Finset ℝ², N ≤ W.card → NonCollinearFor 5 (W : Set ℝ²) →
    ∀ G H : MvPolynomial (Fin 2) ℝ, G * H ≠ 0 → (G * H).totalDegree ≤ d →
    ∀ A : Finset (AffineSubspace ℝ ℝ²),
      (∀ L ∈ A, L ∈ linesWithPointsFor 4 (W : Set ℝ²) ∧
        4 ≤ (W.filter (fun p => p ∈ L ∧ eval (fun i => p i) (G * H) = 0)).card ∧
        (W.filter (fun p => p ∈ L ∧ eval (fun i => p i) G = 0)).card < 4 ∧
        (W.filter (fun p => p ∈ L ∧ eval (fun i => p i) H = 0)).card < 4) →
      (A.card : ℝ) ≤ η * (W.card : ℝ) ^ 2

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R4_H2_R2.H1 := by
  intro base mixed d
  induction d with
  | zero =>
    intro η hη
    obtain ⟨N, hN⟩ := base 0 η hη
    refine ⟨N, ?_⟩
    intro W hw hc F hf hd
    apply hN W hw hc F _ hf hd
    rintro ⟨G, H, _, hG, _⟩
    omega
  | succ d ih =>
    intro η hη
    have hp : 0 < η / 3 := by positivity
    obtain ⟨N, hN⟩ := ih (η / 3) hp
    obtain ⟨M, hM⟩ := mixed (d + 1) (η / 3) hp
    obtain ⟨K, hK⟩ := base (d + 1) η hη
    refine ⟨max K (max N M), ?_⟩
    intro W hw hc F hf hd A ha
    by_cases fac : ∃ G H : MvPolynomial (Fin 2) ℝ, F = G * H ∧
      G.totalDegree < F.totalDegree ∧ H.totalDegree < F.totalDegree
    · obtain ⟨G, H, rfl, hg, hh⟩ := fac
      have hn := (le_max_left N M).trans ((le_max_right K _).trans hw)
      have hm := (le_max_right N M).trans ((le_max_right K _).trans hw)
      let rich (P : MvPolynomial (Fin 2) ℝ) (L : AffineSubspace ℝ ℝ²) :=
        4 ≤ (W.filter (fun p => p ∈ L ∧ eval (fun i => p i) P = 0)).card
      let B := A.filter (rich G)
      let C := A.filter (fun L => ¬ rich G L)
      let D := C.filter (rich H)
      let E := C.filter (fun L => ¬ rich H L)
      have hb := hN W hn hc G (left_ne_zero_of_mul hf) (by omega) B (by
        intro L hl
        obtain ⟨haL, hr⟩ := Finset.mem_filter.mp hl
        exact ⟨(ha L haL).1, hr⟩)
      have hd' := hN W hn hc H (right_ne_zero_of_mul hf) (by omega) D (by
        intro L hl
        obtain ⟨hcL, hr⟩ := Finset.mem_filter.mp hl
        exact ⟨(ha L (Finset.mem_filter.mp hcL).1).1, hr⟩)
      have he := hM W hm hc G H hf hd E (by
        intro L hl
        obtain ⟨hcL, hr⟩ := Finset.mem_filter.mp hl
        obtain ⟨haL, hs⟩ := Finset.mem_filter.mp hcL
        exact ⟨(ha L haL).1, (ha L haL).2, lt_of_not_ge hs, lt_of_not_ge hr⟩)
      have hbc : B.card + C.card = A.card := Finset.card_filter_add_card_filter_not ..
      have hde : D.card + E.card = C.card := Finset.card_filter_add_card_filter_not ..
      have eqn : (B.card : ℝ) + D.card + E.card = A.card := by
        exact_mod_cast (show B.card + D.card + E.card = A.card by omega)
      linarith
    · exact hK W ((le_max_left _ _).trans hw) hc F fac hf hd A ha

end OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R4_H2_R2_H1_R1
