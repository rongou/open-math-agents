import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H2_R1_H2_R1_H1_R2

-- Irreducible divisor cover for bivariate real polynomials (adapting component_cover by @ubuwaits)
namespace Erdos101R1H2R2H2

open EuclideanGeometry MvPolynomial
open scoped Classical

private lemma irreducible_degree_pos {F : MvPolynomial (Fin 2) ℝ} (h : Irreducible F) :
    0 < F.totalDegree := by
  by_contra! hdeg
  have he := totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero hdeg)
  have hc : F.coeff 0 ≠ 0 := by
    intro hz
    rw [hz, map_zero] at he
    exact h.ne_zero he
  exact h.not_isUnit (he ▸ (isUnit_iff_ne_zero.mpr hc).map C)

private lemma count_factors_le_degree (s : Multiset (MvPolynomial (Fin 2) ℝ))
    (hs : ∀ F ∈ s, Irreducible F) : s.card ≤ s.prod.totalDegree := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons F s ih =>
    have hF := hs F (by simp)
    have hr : ∀ G ∈ s, Irreducible G := fun G hG => hs G (by simp [hG])
    have hn : s.prod ≠ 0 := fun he => (hr 0 (Multiset.prod_eq_zero_iff.mp he)).ne_zero rfl
    rw [Multiset.card_cons, Multiset.prod_cons, totalDegree_mul_of_isDomain hF.ne_zero hn]
    have := irreducible_degree_pos hF
    have := ih hr
    omega

theorem component_cover_dvd (d : ℕ) (F : MvPolynomial (Fin 2) ℝ) (hF : F ≠ 0)
    (hdeg : F.totalDegree ≤ d) :
    ∃ C : Finset (MvPolynomial (Fin 2) ℝ), C.card ≤ d ∧
      (∀ g ∈ C, Irreducible g ∧ g.totalDegree ≤ d ∧ g ∣ F) ∧
      ∀ p : ℝ², eval (fun i => p i) F = 0 → ∃ g ∈ C, eval (fun i => p i) g = 0 := by
  classical
  obtain ⟨s, hprime, hassoc⟩ := UniqueFactorizationMonoid.exists_prime_factors F hF
  have hirr : ∀ G ∈ s, Irreducible G := fun G hG => (hprime G hG).irreducible
  have hcard : s.toFinset.card ≤ d :=
    ((Multiset.toFinset_card_le _).trans
      ((count_factors_le_degree s hirr).trans (totalDegree_le_of_dvd_of_isDomain hassoc.dvd hF))).trans hdeg
  refine ⟨s.toFinset, hcard, ?_, ?_⟩
  · intro g hg
    have hm := Multiset.mem_toFinset.mp hg
    have hdvd : g ∣ F := (Multiset.dvd_prod hm).trans hassoc.dvd
    exact ⟨hirr g hm, (totalDegree_le_of_dvd_of_isDomain hdvd hF).trans hdeg, hdvd⟩
  · intro p hp
    let e := eval (fun i => p i)
    have hz : e s.prod = 0 := (Associated.map e hassoc).eq_zero_iff.mpr hp
    rw [← Multiset.prod_hom s e] at hz
    obtain ⟨g, hg, he⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp hz)
    exact ⟨g, Multiset.mem_toFinset.mpr hg, he⟩

end Erdos101R1H2R2H2

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R1_H2_R1_H2_R1_H1_R2.H2 :=
  Erdos101R1H2R2H2.component_cover_dvd
