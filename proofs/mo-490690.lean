import OMAStatements.S_mo_490690

namespace OMA_mo_490690_Proof

open OMA.S_mo_490690 MvPolynomial

private lemma piMat_skew (i j : Fin 4) : piMat i j = -piMat j i := by
  fin_cases i <;> fin_cases j <;> simp [piMat]

private lemma bracket_skew (f g : MvPolynomial (Fin 4) ℂ) :
    heisenbergBracket f g = -heisenbergBracket g f := by
  unfold heisenbergBracket
  rw [Finset.sum_comm]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [piMat_skew j i]
  ring

private lemma bracket_leibniz (f g h : MvPolynomial (Fin 4) ℂ) :
    heisenbergBracket f (g * h) = heisenbergBracket f g * h + g * heisenbergBracket f h := by
  unfold heisenbergBracket
  simp only [Derivation.leibniz, smul_eq_mul]
  have hsplit :
      (∑ i : Fin 4, ∑ j : Fin 4,
        piMat i j * pderiv i f * (g * pderiv j h + h * pderiv j g)) =
      (∑ i : Fin 4, ∑ j : Fin 4, piMat i j * pderiv i f * pderiv j g * h) +
      (∑ i : Fin 4, ∑ j : Fin 4, g * (piMat i j * pderiv i f * pderiv j h)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hsplit]
  have hL : (∑ i : Fin 4, ∑ j : Fin 4, piMat i j * pderiv i f * pderiv j g * h) =
      (∑ i : Fin 4, ∑ j : Fin 4, piMat i j * pderiv i f * pderiv j g) * h := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => (Finset.sum_mul _ _ _).symm
  have hR : (∑ i : Fin 4, ∑ j : Fin 4, g * (piMat i j * pderiv i f * pderiv j h)) =
      g * (∑ i : Fin 4, ∑ j : Fin 4, piMat i j * pderiv i f * pderiv j h) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
  rw [hL, hR]

private lemma pderiv_comm_local (i j : Fin 4) (f : MvPolynomial (Fin 4) ℂ) :
    pderiv i (pderiv j f) = pderiv j (pderiv i f) := by
  induction f using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p k hp =>
    simp only [Derivation.leibniz, pderiv_X, smul_eq_mul, map_add]
    by_cases hik : i = k <;> by_cases hjk : j = k
    · subst hik; subst hjk; rfl
    · subst hik; simp [hjk, hp]; ring
    · subst hjk; simp [hik, hp]; ring
    · simp [hik, hjk, hp]

private noncomputable def jacobiExpr (i k l : Fin 4) : MvPolynomial (Fin 4) ℂ :=
  ∑ j : Fin 4,
    (piMat i j * pderiv j (piMat k l) +
     piMat k j * pderiv j (piMat l i) +
     piMat l j * pderiv j (piMat i k))

private lemma jacobiExpr_cycle (i k l : Fin 4) : jacobiExpr i k l = jacobiExpr k l i := by
  unfold jacobiExpr
  refine Finset.sum_congr rfl fun j _ => by ring

private lemma jacobiExpr_swap12 (i k l : Fin 4) : jacobiExpr i k l = -jacobiExpr k i l := by
  unfold jacobiExpr
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [piMat_skew k l, piMat_skew l i, piMat_skew i k, map_neg, map_neg, map_neg]
  ring

private lemma jacobiExpr_diag12 (i l : Fin 4) : jacobiExpr i i l = 0 := by
  have h := jacobiExpr_swap12 i i l
  have h2 : (2 : MvPolynomial (Fin 4) ℂ) * jacobiExpr i i l = 0 := by
    calc (2 : MvPolynomial (Fin 4) ℂ) * jacobiExpr i i l
        = jacobiExpr i i l + jacobiExpr i i l := by ring
      _ = jacobiExpr i i l + (-jacobiExpr i i l) := by nth_rw 2 [h]
      _ = 0 := add_neg_cancel _
  exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

private lemma pderiv_two (j : Fin 4) : pderiv j (2 : MvPolynomial (Fin 4) ℂ) = 0 := by
  have h : (2 : MvPolynomial (Fin 4) ℂ) = C 2 := (map_ofNat C 2).symm
  rw [h, pderiv_C]

private lemma jacobiExpr_012 : jacobiExpr 0 1 2 = 0 := by
  unfold jacobiExpr
  simp [Fin.sum_univ_four, piMat, pderiv_X, smul_eq_mul]
  ring

private lemma jacobiExpr_013 : jacobiExpr 0 1 3 = 0 := by
  unfold jacobiExpr
  simp [Fin.sum_univ_four, piMat, pderiv_X, smul_eq_mul, pderiv_two]
  ring

private lemma jacobiExpr_023 : jacobiExpr 0 2 3 = 0 := by
  unfold jacobiExpr
  simp [Fin.sum_univ_four, piMat, pderiv_X, smul_eq_mul]
  ring

private lemma jacobiExpr_123 : jacobiExpr 1 2 3 = 0 := by
  unfold jacobiExpr
  simp [Fin.sum_univ_four, piMat, pderiv_X, smul_eq_mul, pderiv_two]
  ring

private lemma pderiv_piMat_jacobi (i k l : Fin 4) : jacobiExpr i k l = 0 := by
  by_cases hik : i = k
  · subst hik; exact jacobiExpr_diag12 i l
  by_cases hkl : k = l
  · subst hkl; rw [jacobiExpr_cycle]; exact jacobiExpr_diag12 k i
  by_cases hli : l = i
  · subst hli; rw [jacobiExpr_cycle, jacobiExpr_cycle]; exact jacobiExpr_diag12 l k
  have hlt : ∀ a b c : Fin 4, a < b → b < c → jacobiExpr a b c = 0 := by
    intro a b c hab hbc
    fin_cases a <;> fin_cases b <;> fin_cases c <;> simp at hab hbc
    · exact jacobiExpr_012
    · exact jacobiExpr_013
    · exact jacobiExpr_023
    · exact jacobiExpr_123
  rcases lt_or_gt_of_ne hik with h1 | h1
  · rcases lt_or_gt_of_ne hkl with h2 | h2
    · exact hlt i k l h1 h2
    · rcases lt_or_gt_of_ne hli with h3 | h3
      · rw [jacobiExpr_cycle, jacobiExpr_cycle]; exact hlt l i k h3 h1
      · rw [jacobiExpr_swap12, jacobiExpr_cycle]
        simp [hlt i l k h3 h2]
  · rcases lt_or_gt_of_ne hkl with h2 | h2
    · rcases lt_or_gt_of_ne hli with h3 | h3
      · rw [jacobiExpr_cycle]; exact hlt k l i h2 h3
      · rw [jacobiExpr_swap12]; simp [hlt k i l h1 h3]
    · rw [jacobiExpr_cycle, jacobiExpr_swap12]
      simp [hlt l k i h2 h1]

private lemma pderiv_term (j : Fin 4) (a b c : MvPolynomial (Fin 4) ℂ) :
    pderiv j (a * b * c) =
      pderiv j a * b * c + a * pderiv j b * c + a * b * pderiv j c := by
  simp only [Derivation.leibniz, smul_eq_mul]
  ring

private lemma bracket_nested (f g h : MvPolynomial (Fin 4) ℂ) :
    heisenbergBracket f (heisenbergBracket g h) =
      (∑ i : Fin 4, ∑ k : Fin 4, ∑ l : Fin 4,
        (∑ j : Fin 4, piMat i j * pderiv j (piMat k l)) * pderiv i f * pderiv k g * pderiv l h) +
      (∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4, ∑ l : Fin 4,
        piMat i j * piMat k l * pderiv i f * pderiv j (pderiv k g) * pderiv l h) +
      (∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4, ∑ l : Fin 4,
        piMat i j * piMat k l * pderiv i f * pderiv k g * pderiv j (pderiv l h)) := by
  unfold heisenbergBracket
  simp only [map_sum, pderiv_term, Finset.mul_sum, mul_add, Finset.sum_add_distrib]
  have h1 :
      (∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4, ∑ l : Fin 4,
        piMat i j * pderiv i f * (pderiv j (piMat k l) * pderiv k g * pderiv l h)) =
      (∑ i : Fin 4, ∑ k : Fin 4, ∑ l : Fin 4,
        (∑ j : Fin 4, piMat i j * pderiv j (piMat k l)) * pderiv i f * pderiv k g * pderiv l h) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have h2 :
      (∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4, ∑ l : Fin 4,
        piMat i j * pderiv i f * (piMat k l * pderiv j (pderiv k g) * pderiv l h)) =
      (∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4, ∑ l : Fin 4,
        piMat i j * piMat k l * pderiv i f * pderiv j (pderiv k g) * pderiv l h) := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
  have h3 :
      (∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4, ∑ l : Fin 4,
        piMat i j * pderiv i f * (piMat k l * pderiv k g * pderiv j (pderiv l h))) =
      (∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4, ∑ l : Fin 4,
        piMat i j * piMat k l * pderiv i f * pderiv k g * pderiv j (pderiv l h)) := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
  rw [← h1, ← h2, ← h3]

private lemma sum4_reindex {α : Type} [AddCommMonoid α] (F : Fin 4 → Fin 4 → Fin 4 → Fin 4 → α) :
    (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4, F a b c d) =
      ∑ c : Fin 4, ∑ d : Fin 4, ∑ b : Fin 4, ∑ a : Fin 4, F a b c d := by
  calc (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4, F a b c d)
      = ∑ a : Fin 4, ∑ c : Fin 4, ∑ b : Fin 4, ∑ d : Fin 4, F a b c d := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ c : Fin 4, ∑ a : Fin 4, ∑ b : Fin 4, ∑ d : Fin 4, F a b c d := Finset.sum_comm
    _ = ∑ c : Fin 4, ∑ a : Fin 4, ∑ d : Fin 4, ∑ b : Fin 4, F a b c d := by
          refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ c : Fin 4, ∑ d : Fin 4, ∑ a : Fin 4, ∑ b : Fin 4, F a b c d := by
          refine Finset.sum_congr rfl fun c _ => Finset.sum_comm
    _ = ∑ c : Fin 4, ∑ d : Fin 4, ∑ b : Fin 4, ∑ a : Fin 4, F a b c d := by
          refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => Finset.sum_comm

private lemma second_deriv_cancel (f g h : MvPolynomial (Fin 4) ℂ) :
    (∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4, ∑ l : Fin 4,
      piMat i j * piMat k l * pderiv i f * pderiv j (pderiv k g) * pderiv l h) +
    (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
      piMat a b * piMat c d * pderiv a h * pderiv c f * pderiv b (pderiv d g)) = 0 := by
  have hre := sum4_reindex (fun a b c d =>
    piMat a b * piMat c d * pderiv a h * pderiv c f * pderiv b (pderiv d g))
  rw [hre]
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ =>
    Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun l _ => ?_
  rw [piMat_skew l k, pderiv_comm_local k j]
  ring

private lemma first_deriv_cancel (f g h : MvPolynomial (Fin 4) ℂ) :
    (∑ i : Fin 4, ∑ k : Fin 4, ∑ l : Fin 4,
      (∑ j : Fin 4, piMat i j * pderiv j (piMat k l)) * pderiv i f * pderiv k g * pderiv l h) +
    (∑ k : Fin 4, ∑ l : Fin 4, ∑ i : Fin 4,
      (∑ j : Fin 4, piMat k j * pderiv j (piMat l i)) * pderiv k g * pderiv l h * pderiv i f) +
    (∑ l : Fin 4, ∑ i : Fin 4, ∑ k : Fin 4,
      (∑ j : Fin 4, piMat l j * pderiv j (piMat i k)) * pderiv l h * pderiv i f * pderiv k g) = 0 := by
  have h2 :
      (∑ k : Fin 4, ∑ l : Fin 4, ∑ i : Fin 4,
        (∑ j : Fin 4, piMat k j * pderiv j (piMat l i)) * pderiv k g * pderiv l h * pderiv i f) =
      (∑ i : Fin 4, ∑ k : Fin 4, ∑ l : Fin 4,
        (∑ j : Fin 4, piMat k j * pderiv j (piMat l i)) * pderiv i f * pderiv k g * pderiv l h) := by
    calc (∑ k : Fin 4, ∑ l : Fin 4, ∑ i : Fin 4,
            (∑ j : Fin 4, piMat k j * pderiv j (piMat l i)) * pderiv k g * pderiv l h * pderiv i f)
        = ∑ k : Fin 4, ∑ i : Fin 4, ∑ l : Fin 4,
            (∑ j : Fin 4, piMat k j * pderiv j (piMat l i)) * pderiv k g * pderiv l h * pderiv i f := by
            refine Finset.sum_congr rfl fun k _ => Finset.sum_comm
      _ = ∑ i : Fin 4, ∑ k : Fin 4, ∑ l : Fin 4,
            (∑ j : Fin 4, piMat k j * pderiv j (piMat l i)) * pderiv k g * pderiv l h * pderiv i f :=
            Finset.sum_comm
      _ = ∑ i : Fin 4, ∑ k : Fin 4, ∑ l : Fin 4,
            (∑ j : Fin 4, piMat k j * pderiv j (piMat l i)) * pderiv i f * pderiv k g * pderiv l h := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ =>
              Finset.sum_congr rfl fun l _ => by ring
  have h3 :
      (∑ l : Fin 4, ∑ i : Fin 4, ∑ k : Fin 4,
        (∑ j : Fin 4, piMat l j * pderiv j (piMat i k)) * pderiv l h * pderiv i f * pderiv k g) =
      (∑ i : Fin 4, ∑ k : Fin 4, ∑ l : Fin 4,
        (∑ j : Fin 4, piMat l j * pderiv j (piMat i k)) * pderiv i f * pderiv k g * pderiv l h) := by
    calc (∑ l : Fin 4, ∑ i : Fin 4, ∑ k : Fin 4,
            (∑ j : Fin 4, piMat l j * pderiv j (piMat i k)) * pderiv l h * pderiv i f * pderiv k g)
        = ∑ i : Fin 4, ∑ l : Fin 4, ∑ k : Fin 4,
            (∑ j : Fin 4, piMat l j * pderiv j (piMat i k)) * pderiv l h * pderiv i f * pderiv k g :=
            Finset.sum_comm
      _ = ∑ i : Fin 4, ∑ k : Fin 4, ∑ l : Fin 4,
            (∑ j : Fin 4, piMat l j * pderiv j (piMat i k)) * pderiv l h * pderiv i f * pderiv k g := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ i : Fin 4, ∑ k : Fin 4, ∑ l : Fin 4,
            (∑ j : Fin 4, piMat l j * pderiv j (piMat i k)) * pderiv i f * pderiv k g * pderiv l h := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ =>
              Finset.sum_congr rfl fun l _ => by ring
  rw [h2, h3]
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun l _ => ?_
  have hjac := pderiv_piMat_jacobi i k l
  unfold jacobiExpr at hjac
  simp only [Finset.sum_add_distrib] at hjac
  calc (∑ j : Fin 4, piMat i j * pderiv j (piMat k l)) * pderiv i f * pderiv k g * pderiv l h +
        (∑ j : Fin 4, piMat k j * pderiv j (piMat l i)) * pderiv i f * pderiv k g * pderiv l h +
        (∑ j : Fin 4, piMat l j * pderiv j (piMat i k)) * pderiv i f * pderiv k g * pderiv l h
      = ((∑ j : Fin 4, piMat i j * pderiv j (piMat k l)) +
         (∑ j : Fin 4, piMat k j * pderiv j (piMat l i)) +
         (∑ j : Fin 4, piMat l j * pderiv j (piMat i k))) *
        pderiv i f * pderiv k g * pderiv l h := by ring
    _ = 0 := by rw [hjac]; ring

private lemma bracket_jacobi (f g h : MvPolynomial (Fin 4) ℂ) :
    heisenbergBracket f (heisenbergBracket g h) +
    heisenbergBracket g (heisenbergBracket h f) +
    heisenbergBracket h (heisenbergBracket f g) = 0 := by
  rw [bracket_nested f g h, bracket_nested g h f, bracket_nested h f g]
  have hf := first_deriv_cancel f g h
  have hs1 := second_deriv_cancel f g h
  have hs2 := second_deriv_cancel g h f
  have hs3 := second_deriv_cancel h f g
  linear_combination hf + hs1 + hs2 + hs3

end OMA_mo_490690_Proof

theorem OMA.solution : type_of% @OMA.S_mo_490690.main := by
  refine ⟨OMA_mo_490690_Proof.bracket_skew,
    OMA_mo_490690_Proof.bracket_leibniz,
    OMA_mo_490690_Proof.bracket_jacobi, ?_, ?_, ?_⟩
  · simp [OMA.S_mo_490690.heisenbergBracket, Fin.sum_univ_four, OMA.S_mo_490690.piMat,
      MvPolynomial.pderiv_X]
  · simp [OMA.S_mo_490690.heisenbergBracket, Fin.sum_univ_four, OMA.S_mo_490690.piMat,
      MvPolynomial.pderiv_X]
  · simp [OMA.S_mo_490690.heisenbergBracket, Fin.sum_univ_four, OMA.S_mo_490690.piMat,
      MvPolynomial.pderiv_X]
