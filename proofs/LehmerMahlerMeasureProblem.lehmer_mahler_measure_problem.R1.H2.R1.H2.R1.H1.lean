import OMAReductions.R_LehmerMahlerMeasureProblem_lehmer_mahler_measure_problem_R1_H2_R1_H2_R1
import Mathlib

/-!
# Proof of `LehmerMahlerMeasureProblem.lehmer_mahler_measure_problem.R1.H2.R1.H2.R1.H1`

Monic degree-`4` integer polynomials with Mahler measure at most `2` have all complex roots of
modulus at most `2`, forcing every integer coefficient to have absolute value at most `3^4 = 81`.
Thus only finitely many such polynomials exist, giving a uniform gap `c > 1`.
-/

open Polynomial

private lemma prod_X_sub_C_coeff_bound (s : Multiset ℂ) (hs : ∀ a ∈ s, ‖a‖ ≤ 2) :
    ∀ k : ℕ, ‖((s.map fun a => Polynomial.X - Polynomial.C a).prod).coeff k‖ ≤ (3 : ℝ) ^ s.card := by
  induction s using Multiset.induction_on with
  | empty =>
    intro k
    simp only [Multiset.map_zero, Multiset.prod_zero, Multiset.card_zero, pow_zero]
    cases k with
    | zero => rw [Polynomial.coeff_one_zero, norm_one]
    | succ k => simp [Polynomial.coeff_one]
  | cons a s ih =>
    have ha : ‖a‖ ≤ 2 := hs a (Multiset.mem_cons_self a s)
    have hs' : ∀ b ∈ s, ‖b‖ ≤ 2 := fun b hb => hs b (Multiset.mem_cons_of_mem hb)
    have ih' := ih hs'
    intro k
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons]
    set Q : ℂ[X] := (s.map fun b => Polynomial.X - Polynomial.C b).prod
    have hmul : (Polynomial.X - Polynomial.C a) * Q = Polynomial.X * Q - Polynomial.C a * Q :=
      sub_mul _ _ _
    rw [hmul, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
    cases k with
    | zero =>
      rw [Polynomial.coeff_X_mul_zero, zero_sub, norm_neg, norm_mul]
      have h0 : ‖Q.coeff 0‖ ≤ (3 : ℝ) ^ s.card := ih' 0
      have hnn : (0 : ℝ) ≤ ‖Q.coeff 0‖ := norm_nonneg _
      have h3nn : (0 : ℝ) ≤ (3 : ℝ) ^ s.card := by positivity
      calc
        ‖a‖ * ‖Q.coeff 0‖ ≤ 2 * (3 : ℝ) ^ s.card := mul_le_mul ha h0 hnn (by norm_num)
        _ ≤ 3 * (3 : ℝ) ^ s.card := by linarith
        _ = (3 : ℝ) ^ (s.card + 1) := by rw [pow_succ']
    | succ k =>
      rw [Polynomial.coeff_X_mul]
      have hk1 : ‖Q.coeff k‖ ≤ (3 : ℝ) ^ s.card := ih' k
      have hk2 : ‖Q.coeff (k + 1)‖ ≤ (3 : ℝ) ^ s.card := ih' (k + 1)
      have hnn : (0 : ℝ) ≤ ‖Q.coeff (k + 1)‖ := norm_nonneg _
      calc
        ‖Q.coeff k - a * Q.coeff (k + 1)‖
            ≤ ‖Q.coeff k‖ + ‖a * Q.coeff (k + 1)‖ := norm_sub_le _ _
        _ = ‖Q.coeff k‖ + ‖a‖ * ‖Q.coeff (k + 1)‖ := by rw [norm_mul]
        _ ≤ (3 : ℝ) ^ s.card + 2 * (3 : ℝ) ^ s.card := by
              have hprod : ‖a‖ * ‖Q.coeff (k + 1)‖ ≤ 2 * (3 : ℝ) ^ s.card :=
                mul_le_mul ha hk2 hnn (by norm_num)
              linarith
        _ = 3 * (3 : ℝ) ^ s.card := by ring
        _ = (3 : ℝ) ^ (s.card + 1) := by rw [pow_succ']

private lemma root_norm_le_mahlerMeasure {g : ℂ[X]} (hg : g.Monic) {a : ℂ} (ha : a ∈ g.roots) :
    ‖a‖ ≤ LehmerMahlerMeasureProblem.mahlerMeasure g := by
  unfold LehmerMahlerMeasureProblem.mahlerMeasure
  rw [hg.leadingCoeff, norm_one, one_mul]
  rcases Multiset.exists_cons_of_mem ha with ⟨t, ht⟩
  rw [ht, Multiset.map_cons, Multiset.prod_cons]
  have hone : (1 : ℝ) ≤ (t.map fun z : ℂ => max (1 : ℝ) ‖z‖).prod := by
    clear ht
    induction t using Multiset.induction_on with
    | empty => simp
    | cons z s ih =>
      simp only [Multiset.map_cons, Multiset.prod_cons]
      have hz : (1 : ℝ) ≤ max (1 : ℝ) ‖z‖ := le_max_left 1 ‖z‖
      nlinarith
  have hpos : (0 : ℝ) ≤ max (1 : ℝ) ‖a‖ := le_trans (by norm_num) (le_max_left 1 ‖a‖)
  have hle : ‖a‖ ≤ max (1 : ℝ) ‖a‖ := le_max_right 1 ‖a‖
  nlinarith

private lemma coeff_abs_le_81 {f : ℤ[X]} (hmonic : f.Monic) (hdeg : f.natDegree = 4)
    (hm : LehmerMahlerMeasureProblem.mahlerMeasureZ f ≤ 2) (k : ℕ) :
    |f.coeff k| ≤ 81 := by
  set g : ℂ[X] := f.map (algebraMap ℤ ℂ)
  have hg_monic : g.Monic := hmonic.map (algebraMap ℤ ℂ)
  have hg_deg : g.natDegree = 4 := by
    rw [hmonic.natDegree_map (algebraMap ℤ ℂ), hdeg]
  have hsplits : g.Splits := IsAlgClosed.splits g
  have hroots_card : g.roots.card = 4 := by
    rw [hsplits.natDegree_eq_card_roots.symm, hg_deg]
  have hprod : (g.roots.map fun a => Polynomial.X - Polynomial.C a).prod = g :=
    Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hg_monic (by rw [hroots_card, hg_deg])
  have hroots_le : ∀ a ∈ g.roots, ‖a‖ ≤ 2 := fun a ha =>
    le_trans (root_norm_le_mahlerMeasure hg_monic ha) hm
  have hbound : ‖g.coeff k‖ ≤ (81 : ℝ) := by
    have h := prod_X_sub_C_coeff_bound g.roots hroots_le k
    rw [hprod, hroots_card] at h
    norm_num at h
    exact h
  have hcoeff : g.coeff k = ((f.coeff k : ℤ) : ℂ) := by
    simp [g]
  rw [hcoeff, Complex.norm_intCast] at hbound
  exact_mod_cast hbound

private lemma finite_bounded_deg4 :
    ({f : ℤ[X] | f.natDegree = 4 ∧ ∀ k : ℕ, |f.coeff k| ≤ 81} : Set ℤ[X]).Finite := by
  let B : Set (Fin 5 → ℤ) := Set.univ.pi fun _ => Set.Icc (-81 : ℤ) 81
  have hB : B.Finite := Set.Finite.pi fun _ => Set.finite_Icc (-81) 81
  refine (hB.image fun c : Fin 5 → ℤ =>
    ∑ i : Fin 5, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)).subset ?_
  intro f ⟨hdeg, hbd⟩
  refine ⟨fun i => f.coeff i, ?_, ?_⟩
  · intro i _
    exact abs_le.mp (hbd i)
  · have hsum := Polynomial.as_sum_range_C_mul_X_pow f
    rw [hdeg] at hsum
    rw [← Fin.sum_univ_eq_sum_range (fun i => Polynomial.C (f.coeff i) * Polynomial.X ^ i) 5] at hsum
    exact hsum.symm

theorem OMA.solution :
    OMA.R_LehmerMahlerMeasureProblem_lehmer_mahler_measure_problem_R1_H2_R1_H2_R1.H1 := by
  let P : Set ℤ[X] :=
    {f : ℤ[X] | f.Monic ∧ Irreducible f ∧ f.reverse = f ∧ f.coeff 0 = 1 ∧
      f.natDegree = 4 ∧ 1 < LehmerMahlerMeasureProblem.mahlerMeasureZ f ∧
      LehmerMahlerMeasureProblem.mahlerMeasureZ f ≤ 2}
  have hP_fin : P.Finite := by
    refine finite_bounded_deg4.subset ?_
    intro f ⟨hmonic, _, _, _, hdeg, _, hm2⟩
    exact ⟨hdeg, coeff_abs_le_81 hmonic hdeg hm2⟩
  let S : Set ℝ := LehmerMahlerMeasureProblem.mahlerMeasureZ '' P
  have hS_fin : S.Finite := hP_fin.image _
  rcases S.eq_empty_or_nonempty with hS_empty | hS_ne
  · refine ⟨2, by norm_num, ?_⟩
    intro f hmonic hirr hrev h0 hdeg hm1
    by_contra hlt
    have hm2 : LehmerMahlerMeasureProblem.mahlerMeasureZ f ≤ 2 := le_of_not_ge hlt
    have hmem : LehmerMahlerMeasureProblem.mahlerMeasureZ f ∈ S :=
      ⟨f, ⟨hmonic, hirr, hrev, h0, hdeg, hm1, hm2⟩, rfl⟩
    rw [hS_empty] at hmem
    exact hmem
  · let F : Finset ℝ := hS_fin.toFinset
    have hF_ne : F.Nonempty := hS_fin.toFinset_nonempty.mpr hS_ne
    let c : ℝ := F.min' hF_ne
    have hc_mem : c ∈ S := hS_fin.mem_toFinset.mp (Finset.min'_mem F hF_ne)
    rcases hc_mem with ⟨f₀, ⟨_, _, _, _, _, hf₀_gt1, hf₀_le2⟩, hf₀_eq⟩
    refine ⟨c, hf₀_eq ▸ hf₀_gt1, ?_⟩
    intro f hmonic hirr hrev h0 hdeg hm1
    by_cases hm2 : LehmerMahlerMeasureProblem.mahlerMeasureZ f ≤ 2
    · have hmem : LehmerMahlerMeasureProblem.mahlerMeasureZ f ∈ F :=
        hS_fin.mem_toFinset.mpr ⟨f, ⟨hmonic, hirr, hrev, h0, hdeg, hm1, hm2⟩, rfl⟩
      exact Finset.min'_le F _ hmem
    · have hgt2 : 2 ≤ LehmerMahlerMeasureProblem.mahlerMeasureZ f := le_of_not_ge hm2
      exact le_trans (hf₀_eq ▸ hf₀_le2) hgt2
