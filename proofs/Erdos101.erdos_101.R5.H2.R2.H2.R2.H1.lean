import OMAReductions.R_Erdos101_erdos_101_R5_H2_R2_H2_R2

/-! Localize four-point lines by an ordered choice of nonlinear irreducible factors. -/

open EuclideanGeometry MvPolynomial
open scoped Classical
open OMA.R_Erdos101_erdos_101_R5 (pencil_bound four_points)

namespace OMA
private lemma irreducible_degree_pos {Q : MvPolynomial (Fin 2) ℝ} (hQ : Irreducible Q) :
    1 ≤ Q.totalDegree := by
  by_contra hlt
  have h0 : Q.totalDegree = 0 := by omega
  have hC := totalDegree_eq_zero_iff_eq_C.mp h0
  have hc0 : Q.coeff 0 ≠ 0 := by
    intro h
    rw [h, map_zero] at hC
    exact hQ.ne_zero hC
  exact hQ.not_isUnit (hC ▸ (isUnit_iff_ne_zero.mpr hc0).map C)

private lemma irreducible_decomp :
    ∀ k : ℕ, ∀ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 → F.totalDegree ≤ k →
      ∃ P : Finset (MvPolynomial (Fin 2) ℝ),
        (∀ Q ∈ P, Irreducible Q ∧ Q ∣ F ∧ 1 ≤ Q.totalDegree) ∧
        (∑ Q ∈ P, Q.totalDegree) ≤ F.totalDegree ∧
        (∀ x : ℝ², eval (fun i => x i) F = 0 ↔ ∃ Q ∈ P, eval (fun i => x i) Q = 0) := by
  intro k
  induction k with
  | zero =>
    intro F hF0 hdeg
    have h0 : F.totalDegree = 0 := Nat.eq_zero_of_le_zero hdeg
    have hC := totalDegree_eq_zero_iff_eq_C.mp h0
    have hc0 : F.coeff 0 ≠ 0 := by
      intro h; rw [h, map_zero] at hC; exact hF0 hC
    refine ⟨∅, by simp, by simp, fun x => ?_⟩
    rw [hC, eval_C]
    simp [hc0]
  | succ k ih =>
    intro F hF0 hdeg
    by_cases hu : IsUnit F
    · refine ⟨∅, by simp, by simp, fun x => ?_⟩
      have hne : eval (fun i => x i) F ≠ 0 := (hu.map (eval (fun i => x i))).ne_zero
      simp [hne]
    · obtain ⟨Q, hQirr, hQdvd⟩ := WfDvdMonoid.exists_irreducible_factor hu hF0
      obtain ⟨R, hFR⟩ := hQdvd
      have hQ0 : Q ≠ 0 := hQirr.ne_zero
      have hR0 : R ≠ 0 := by
        intro h0; rw [h0, mul_zero] at hFR; exact hF0 hFR
      have hQdeg : 1 ≤ Q.totalDegree := irreducible_degree_pos hQirr
      have hdeg_eq : F.totalDegree = Q.totalDegree + R.totalDegree := by
        rw [hFR]
        exact totalDegree_mul_of_isDomain hQ0 hR0
      have hRdeg : R.totalDegree ≤ k := by omega
      obtain ⟨P', hP'prop, hP'sum, hP'zero⟩ := ih R hR0 hRdeg
      refine ⟨insert Q P', ?_, ?_, ?_⟩
      · intro G hG
        rcases Finset.mem_insert.mp hG with rfl | hGP'
        · exact ⟨hQirr, ⟨R, hFR⟩, hQdeg⟩
        · obtain ⟨hGirr, hGdvd, hGdeg⟩ := hP'prop G hGP'
          exact ⟨hGirr, dvd_trans hGdvd ⟨Q, by rw [hFR, mul_comm]⟩, hGdeg⟩
      · by_cases hQP' : Q ∈ P'
        · rw [Finset.insert_eq_of_mem hQP']
          omega
        · rw [Finset.sum_insert hQP']
          omega
      · intro x
        rw [hFR, map_mul, mul_eq_zero, hP'zero x]
        simp only [Finset.mem_insert, exists_eq_or_imp]

private lemma affine_form_of_deg_le_one {Q : MvPolynomial (Fin 2) ℝ} (hd : Q.totalDegree ≤ 1) :
    ∃ a b c : ℝ, Q = C c + C a * X 0 + C b * X 1 := by
  let u : Fin 2 →₀ ℕ := Finsupp.single 0 1
  let v : Fin 2 →₀ ℕ := Finsupp.single 1 1
  refine ⟨Q.coeff u, Q.coeff v, Q.coeff 0, ?_⟩
  apply MvPolynomial.ext
  intro w
  rw [C_mul_X_eq_monomial, C_mul_X_eq_monomial]
  simp only [coeff_add, coeff_C, coeff_monomial]
  have hsum : w 0 + w 1 = w.sum (fun _ n => n) := by
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
  by_cases hw0 : w = 0
  · subst hw0
    have h1 : Finsupp.single (0 : Fin 2) 1 ≠ 0 := by
      intro h; have := DFunLike.congr_fun h 0; simp at this
    have h2 : Finsupp.single (1 : Fin 2) 1 ≠ 0 := by
      intro h; have := DFunLike.congr_fun h 1; simp at this
    simp [h1, h2]
  · by_cases hwu : w = u
    · subst hwu
      have h0 : (0 : Fin 2 →₀ ℕ) ≠ u := by intro h; have := DFunLike.congr_fun h 0; simp [u] at this
      have hvu : Finsupp.single (1 : Fin 2) 1 ≠ u := by intro h; have := DFunLike.congr_fun h 0; simp [u] at this
      have huu : Finsupp.single (0 : Fin 2) 1 = u := rfl
      simp [h0, hvu, huu]
    · by_cases hwv : w = v
      · subst hwv
        have h0 : (0 : Fin 2 →₀ ℕ) ≠ v := by intro h; have := DFunLike.congr_fun h 1; simp [v] at this
        have huv : Finsupp.single (0 : Fin 2) 1 ≠ v := by intro h; have := DFunLike.congr_fun h 0; simp [v] at this
        have hvv : Finsupp.single (1 : Fin 2) 1 = v := rfl
        simp [h0, huv, hvv]
      · have hgt : 1 < w.sum (fun _ n => n) := by
          by_contra hle
          have h01 : w 0 + w 1 ≤ 1 := by omega
          have hcase : (w 0 = 0 ∧ w 1 = 0) ∨ (w 0 = 1 ∧ w 1 = 0) ∨ (w 0 = 0 ∧ w 1 = 1) := by omega
          rcases hcase with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩
          · apply hw0; ext i; fin_cases i <;> simp [h0, h1]
          · apply hwu; ext i; fin_cases i <;> simp [u, h0, h1]
          · apply hwv; ext i; fin_cases i <;> simp [v, h0, h1]
        have hcoeff0 : Q.coeff w = 0 := by
          by_contra hne
          have := le_totalDegree (mem_support_iff.mpr hne)
          omega
        have huw : Finsupp.single (0 : Fin 2) 1 ≠ w := Ne.symm hwu
        have hvw : Finsupp.single (1 : Fin 2) 1 ≠ w := Ne.symm hwv
        simp [Ne.symm hw0, huw, hvw, hcoeff0]

private lemma linear_zeros_le_four {S : Finset ℝ²} (hnc : NonCollinearFor 5 (S : Set ℝ²))
    {Q : MvPolynomial (Fin 2) ℝ} (hQ1 : 1 ≤ Q.totalDegree) (hQle : Q.totalDegree ≤ 1) :
    (S.filter (fun x => eval (fun i => x i) Q = 0)).card ≤ 4 := by
  obtain ⟨a, b, c, hQeq⟩ := affine_form_of_deg_le_one hQle
  have hab : a ≠ 0 ∨ b ≠ 0 := by
    by_contra h
    obtain ⟨ha, hb⟩ := not_or.mp h
    have ha0 : a = 0 := not_not.mp ha
    have hb0 : b = 0 := not_not.mp hb
    rw [ha0, hb0, map_zero, zero_mul, zero_mul, add_zero, add_zero] at hQeq
    rw [hQeq, totalDegree_C] at hQ1
    omega
  by_contra hgt
  have h5 : 5 ≤ (S.filter (fun x => eval (fun i => x i) Q = 0)).card := by omega
  obtain ⟨W, hWsub, hWcard⟩ := Finset.exists_subset_card_eq h5
  have hWS : (W : Set ℝ²) ⊆ (S : Set ℝ²) := fun x hx => (Finset.mem_filter.mp (hWsub hx)).1
  have hWQ : ∀ x ∈ W, c + a * x 0 + b * x 1 = 0 := by
    intro x hx
    have h0 := (Finset.mem_filter.mp (hWsub hx)).2
    rw [hQeq] at h0
    simpa [eval_C, eval_X, map_add, map_mul] using h0
  obtain ⟨p₀, hp₀⟩ := Finset.card_pos.mp (by omega : 0 < W.card)
  have hp₀Q := hWQ p₀ hp₀
  have hWcol : Collinear ℝ (W : Set ℝ²) := by
    rw [collinear_iff_of_mem (show p₀ ∈ (W : Set ℝ²) from hp₀)]
    let v : ℝ² := EuclideanSpace.single 0 (-b) + EuclideanSpace.single 1 a
    refine ⟨v, fun x hx => ?_⟩
    have hxQ := hWQ x hx
    rcases hab with ha | hb
    · refine ⟨(x 1 - p₀ 1) / a, ?_⟩
      ext i
      fin_cases i
      · change x 0 = ((x 1 - p₀ 1) / a) * (v 0) + p₀ 0
        have hv0 : v 0 = -b := by simp [v]
        rw [hv0]
        field_simp [ha]
        linarith
      · change x 1 = ((x 1 - p₀ 1) / a) * (v 1) + p₀ 1
        have hv1 : v 1 = a := by simp [v]
        rw [hv1]
        field_simp [ha]
        ring
    · refine ⟨(x 0 - p₀ 0) / (-b), ?_⟩
      have hnb : -b ≠ 0 := neg_ne_zero.mpr hb
      ext i
      fin_cases i
      · change x 0 = ((x 0 - p₀ 0) / (-b)) * (v 0) + p₀ 0
        have hv0 : v 0 = -b := by simp [v]
        rw [hv0]
        field_simp [hnb]
        ring
      · change x 1 = ((x 0 - p₀ 0) / (-b)) * (v 1) + p₀ 1
        have hv1 : v 1 = a := by simp [v]
        rw [hv1]
        field_simp [hnb]
        linarith
  exact hnc (W : Set ℝ²) hWS W.finite_toSet (by rw [Set.ncard_coe_finset]; exact hWcard) hWcol

private lemma cover_pigeonhole {α β : Type*} [DecidableEq α] [DecidableEq β]
    {I : Finset α} {X : Finset β} {f : α → Finset β}
    (hcov : X ⊆ I.biUnion f) (hX : X.Nonempty) :
    ∃ i ∈ I, X.card ≤ I.card * (f i).card := by
  have hI_ne : I.Nonempty := by
    obtain ⟨x, hx⟩ := hX
    obtain ⟨i, hi, _⟩ := Finset.mem_biUnion.mp (hcov hx)
    exact ⟨i, hi⟩
  obtain ⟨i₀, hi₀, hmax⟩ := Finset.exists_max_image I (fun i => (f i).card) hI_ne
  refine ⟨i₀, hi₀, ?_⟩
  calc
    X.card ≤ (I.biUnion f).card := Finset.card_le_card hcov
    _ ≤ ∑ i ∈ I, (f i).card := Finset.card_biUnion_le
    _ ≤ ∑ _i ∈ I, (f i₀).card := Finset.sum_le_sum fun i hi => hmax i hi
    _ = I.card * (f i₀).card := by simp

end OMA

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R5_H2_R2_H2_R2.H1 := by
  classical
  intro S F d hnc hF0 hFdeg hzero A hA
  obtain ⟨P, hPprop, hPsum, hPzero⟩ := irreducible_decomp d F hF0 hFdeg
  have hPcard : P.card ≤ d := by
    have h1 : P.card ≤ ∑ Q ∈ P, Q.totalDegree := by
      calc
        P.card = ∑ _Q ∈ P, 1 := by simp
        _ ≤ ∑ Q ∈ P, Q.totalDegree := Finset.sum_le_sum fun Q hQ => (hPprop Q hQ).2.2
    omega
  let P_lin : Finset (MvPolynomial (Fin 2) ℝ) := P.filter (fun Q => Q.totalDegree ≤ 1)
  let P_nl : Finset (MvPolynomial (Fin 2) ℝ) := P.filter (fun Q => 2 ≤ Q.totalDegree)
  let Z_lin : Finset ℝ² := S.filter (fun x => ∃ Q ∈ P_lin, eval (fun i => x i) Q = 0)
  have hZlin_card : Z_lin.card ≤ 4 * d := by
    have hsub : Z_lin ⊆ P_lin.biUnion (fun Q => S.filter (fun x => eval (fun i => x i) Q = 0)) := by
      intro x hx
      obtain ⟨hxS, Q, hQP, hQx⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_biUnion.mpr ⟨Q, hQP, Finset.mem_filter.mpr ⟨hxS, hQx⟩⟩
    calc
      Z_lin.card ≤ (P_lin.biUnion (fun Q => S.filter (fun x => eval (fun i => x i) Q = 0))).card :=
        Finset.card_le_card hsub
      _ ≤ ∑ Q ∈ P_lin, (S.filter (fun x => eval (fun i => x i) Q = 0)).card := Finset.card_biUnion_le
      _ ≤ ∑ _Q ∈ P_lin, 4 := Finset.sum_le_sum fun Q hQ => by
            obtain ⟨hQP, hQle⟩ := Finset.mem_filter.mp hQ
            exact linear_zeros_le_four hnc (hPprop Q hQP).2.2 hQle
      _ = P_lin.card * 4 := by simp
      _ ≤ P.card * 4 := Nat.mul_le_mul_right 4 (Finset.card_le_card (Finset.filter_subset _ _))
      _ ≤ 4 * d := by omega
  let bad := Z_lin.biUnion (fun p => A.filter (fun L => p ∈ L))
  have hbad : bad.card ≤ 4 * d * S.card := calc
    _ ≤ ∑ p ∈ Z_lin, (A.filter (fun L => p ∈ L)).card := Finset.card_biUnion_le
    _ ≤ ∑ _p ∈ Z_lin, S.card := Finset.sum_le_sum fun p hp => by
      have := pencil_bound hA (Finset.mem_filter.mp hp).1
      omega
    _ = Z_lin.card * S.card := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ hZlin_card
  let clean := A \ bad
  have hpartition : A.card ≤ bad.card + clean.card := by
    dsimp only [clean]
    have := Finset.card_sdiff_add_card_inter A bad
    have := Finset.card_le_card (Finset.inter_subset_right (s₁ := A) (s₂ := bad))
    omega
  by_cases hc : clean.Nonempty
  · let family (g : Fin 4 → ↥P_nl) := clean.filter fun L =>
      ∃ e : Fin 4 ≃ ↥(S.filter (fun p => p ∈ L)),
        ∀ j, eval (fun i => (e j).val i) (g j).val = 0
    have hcover : clean ⊆ Finset.univ.biUnion family := by
      intro L hL
      obtain ⟨hLA, hn⟩ := Finset.mem_sdiff.mp hL
      let e := (Fintype.equivFinOfCardEq (show Fintype.card ↥(S.filter (fun p => p ∈ L)) = 4 by
        simpa using four_points (hA L hLA))).symm
      have mark (j : Fin 4) : ∃ Q : ↥P_nl, eval (fun i => (e j).val i) Q.val = 0 := by
        obtain ⟨hp, hpL⟩ := Finset.mem_filter.mp (e j).property
        obtain ⟨Q, hQP, hQz⟩ := (hPzero _).mp (hzero _ hp)
        have hdeg : 2 ≤ Q.totalDegree := by
          by_contra! hh
          apply hn
          exact Finset.mem_biUnion.mpr ⟨_, Finset.mem_filter.mpr ⟨hp, Q,
            Finset.mem_filter.mpr ⟨hQP, by omega⟩, hQz⟩, Finset.mem_filter.mpr ⟨hLA, hpL⟩⟩
        exact ⟨⟨Q, Finset.mem_filter.mpr ⟨hQP, hdeg⟩⟩, hQz⟩
      choose g hg using mark
      exact Finset.mem_biUnion.mpr ⟨g, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hL, e, hg⟩⟩
    obtain ⟨g, _, hg⟩ := cover_pigeonhole hcover hc
    have hcount : clean.card ≤ d ^ 4 * (family g).card := by
      have hnl : P_nl.card ≤ d := (Finset.card_filter_le ..).trans hPcard
      simpa using hg.trans (Nat.mul_le_mul_right _ (show
        (Finset.univ : Finset (Fin 4 → ↥P_nl)).card ≤ d ^ 4 by
          simpa using Nat.pow_le_pow_left hnl 4))
    refine ⟨family g, fun L hL => (Finset.mem_sdiff.mp (Finset.mem_filter.mp hL).1).1,
      by omega, fun _ => ⟨fun j => (g j).val, ?_, fun L hL => (Finset.mem_filter.mp hL).2⟩⟩
    intro j
    obtain ⟨hm, hd⟩ := Finset.mem_filter.mp (g j).property
    exact ⟨(hPprop _ hm).1, (hPprop _ hm).2.1, hd⟩
  · have he := Finset.not_nonempty_iff_eq_empty.mp hc
    rw [he, Finset.card_empty] at hpartition
    exact ⟨∅, Finset.empty_subset _, by simpa using (show A.card ≤ 4 * d * S.card by omega),
      fun h => (Finset.not_nonempty_empty h).elim⟩
