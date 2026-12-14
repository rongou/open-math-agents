import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H4_R1
import Mathlib

/-!
Reduction of `OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H4_R1.H2`:
Sampled derivative root-energy bound from the real-axis slice deficit.
Combines iterated Rolle on slices with the four sampled Crofton / Fourier quadrature estimates.
-/

namespace OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H4_R1_H2_R1

open Polynomial MeasureTheory Real
open scoped ENNReal

namespace Erdos114RolleAux

open Polynomial Complex Set

private noncomputable def polyConj (p : ℂ[X]) : ℂ[X] :=
  p.map (starRingEnd ℂ)

private lemma polyConj_eval (p : ℂ[X]) (z : ℂ) :
    (polyConj p).eval z = star (p.eval (star z)) := by
  unfold polyConj
  rw [Polynomial.eval_map]
  have h1 : Polynomial.eval₂ (starRingEnd ℂ) z p =
      (starRingEnd ℂ) (p.eval ((starRingEnd ℂ) z)) := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simp [eval₂_add, eval_add, map_add, hp, hq]
    | monomial n a =>
      simp only [eval₂_monomial, eval_monomial, map_mul, map_pow, RingHomCompTriple.comp_apply]
      congr 1
  simpa using h1

private lemma polyConj_natDegree_le (p : ℂ[X]) : (polyConj p).natDegree ≤ p.natDegree :=
  Polynomial.natDegree_map_le

private lemma polyConj_derivative (p : ℂ[X]) :
    (polyConj p).derivative = polyConj p.derivative := by
  unfold polyConj
  exact Polynomial.derivative_map p (starRingEnd ℂ)

private noncomputable def rotPoly (G : ℂ[X]) (θ : ℝ) : ℂ[X] :=
  G.comp (C (Complex.exp ((θ : ℂ) * Complex.I)) * X)

private lemma rotPoly_eval (G : ℂ[X]) (θ : ℝ) (z : ℂ) :
    (rotPoly G θ).eval z = G.eval (Complex.exp ((θ : ℂ) * Complex.I) * z) := by
  simp [rotPoly, eval_comp]

private lemma rotPoly_natDegree_le (G : ℂ[X]) (θ : ℝ) : (rotPoly G θ).natDegree ≤ G.natDegree := by
  unfold rotPoly
  calc (G.comp (C (Complex.exp ((θ : ℂ) * Complex.I)) * X)).natDegree
      ≤ G.natDegree * (C (Complex.exp ((θ : ℂ) * Complex.I)) * X).natDegree :=
        Polynomial.natDegree_comp_le
    _ ≤ G.natDegree * 1 := by
        apply Nat.mul_le_mul_left
        exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
    _ = G.natDegree := Nat.mul_one _

private lemma rotPoly_derivative_eval (G : ℂ[X]) (θ : ℝ) (z : ℂ) :
    (rotPoly G θ).derivative.eval z =
      Complex.exp ((θ : ℂ) * Complex.I) *
        G.derivative.eval (Complex.exp ((θ : ℂ) * Complex.I) * z) := by
  unfold rotPoly
  rw [Polynomial.derivative_comp, eval_mul, eval_comp]
  simp only [Polynomial.derivative_C_mul, Polynomial.derivative_X, mul_one, eval_C, eval_mul,
    eval_X]

private noncomputable def slicePolyC (G : ℂ[X]) (θ h : ℝ) : ℂ[X] :=
  C ((2 * Complex.I)⁻¹) *
    ((rotPoly G θ).comp (X + C ((h : ℂ) * Complex.I)) -
      (polyConj (rotPoly G θ)).comp (X - C ((h : ℂ) * Complex.I)))

private lemma slicePolyC_eval (G : ℂ[X]) (θ h : ℝ) (w : ℂ) :
    (slicePolyC G θ h).eval w =
      (G.eval (Complex.exp ((θ : ℂ) * Complex.I) * (w + (h : ℂ) * Complex.I)) -
        star (G.eval (Complex.exp ((θ : ℂ) * Complex.I) * (star w + (h : ℂ) * Complex.I)))) /
        (2 * Complex.I) := by
  unfold slicePolyC
  simp only [eval_mul, eval_C, eval_sub, eval_comp, eval_add, eval_X, rotPoly_eval, polyConj_eval,
    div_eq_inv_mul]
  congr 1
  congr 1
  congr 1
  congr 1
  congr 1
  simp [star_sub, star_mul, Complex.conj_ofReal, Complex.conj_I]
  ring

private lemma slicePolyC_eval_real (G : ℂ[X]) (θ h x : ℝ) :
    (slicePolyC G θ h).eval (x : ℂ) =
      ((G.eval (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I))).im : ℂ) := by
  rw [slicePolyC_eval]
  have hstar : star (x : ℂ) = (x : ℂ) := Complex.conj_ofReal x
  rw [hstar]
  set z := G.eval (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I))
  have him : (z.im : ℂ) = (z - star z) / (2 * Complex.I) := by
    rw [Complex.star_def, Complex.sub_conj]
    have h2I : (2 * Complex.I : ℂ) ≠ 0 := by norm_num [Complex.I_ne_zero]
    field_simp [h2I]
    push_cast; ring
  exact him.symm

private lemma slicePolyC_natDegree_le (G : ℂ[X]) (θ h : ℝ) :
    (slicePolyC G θ h).natDegree ≤ G.natDegree := by
  unfold slicePolyC
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  refine (Polynomial.natDegree_sub_le _ _).trans ?_
  apply max_le
  · calc ((rotPoly G θ).comp (X + C ((h : ℂ) * Complex.I))).natDegree
        ≤ (rotPoly G θ).natDegree * (X + C ((h : ℂ) * Complex.I)).natDegree :=
          Polynomial.natDegree_comp_le
      _ ≤ G.natDegree * 1 := by
          apply Nat.mul_le_mul (rotPoly_natDegree_le G θ)
          rw [Polynomial.natDegree_X_add_C]
      _ = G.natDegree := Nat.mul_one _
  · calc ((polyConj (rotPoly G θ)).comp (X - C ((h : ℂ) * Complex.I))).natDegree
        ≤ (polyConj (rotPoly G θ)).natDegree * (X - C ((h : ℂ) * Complex.I)).natDegree :=
          Polynomial.natDegree_comp_le
      _ ≤ G.natDegree * 1 := by
          apply Nat.mul_le_mul ((polyConj_natDegree_le _).trans (rotPoly_natDegree_le G θ))
          rw [Polynomial.natDegree_X_sub_C]
      _ = G.natDegree := Nat.mul_one _

private noncomputable def slicePolyR (G : ℂ[X]) (θ h : ℝ) : ℝ[X] :=
  ∑ j ∈ Finset.range (G.natDegree + 1),
    C (((slicePolyC G θ h).coeff j).re) * X ^ j

private lemma slicePolyC_coeff_im_zero (G : ℂ[X]) (θ h : ℝ) (j : ℕ) :
    ((slicePolyC G θ h).coeff j).im = 0 := by
  have hconj : polyConj (slicePolyC G θ h) = slicePolyC G θ h := by
    apply Polynomial.funext
    intro w
    rw [polyConj_eval, slicePolyC_eval, slicePolyC_eval]
    simp only [star_div₀, star_sub, star_mul, star_star]
    simp only [Complex.star_def, map_ofNat, Complex.conj_I]
    ring
  have hc := congrArg (fun p : ℂ[X] => p.coeff j) hconj
  simp only [polyConj, Polynomial.coeff_map] at hc
  have him := congrArg Complex.im hc
  simp only [Complex.conj_im] at him
  linarith

private lemma slicePolyR_map (G : ℂ[X]) (θ h : ℝ) :
    (slicePolyR G θ h).map (algebraMap ℝ ℂ) = slicePolyC G θ h := by
  ext j
  rw [Polynomial.coeff_map]
  unfold slicePolyR
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  by_cases hj : j < G.natDegree + 1
  · rw [Finset.sum_eq_single j]
    · simp only [↓reduceIte]
      apply Complex.ext
      · simp
      · simp [slicePolyC_coeff_im_zero]
    · intro b _ hb; simp [Ne.symm hb]
    · intro hnot; exact absurd (Finset.mem_range.mpr hj) hnot
  · rw [Finset.sum_eq_zero]
    · simp only [map_zero]
      symm
      exact Polynomial.coeff_eq_zero_of_natDegree_lt
        (lt_of_le_of_lt (slicePolyC_natDegree_le G θ h) (by omega))
    · intro b hb
      have hb' : b < G.natDegree + 1 := Finset.mem_range.mp hb
      simp [show j ≠ b by omega]

private lemma slicePolyR_eval (G : ℂ[X]) (θ h x : ℝ) :
    (slicePolyR G θ h).eval x =
      (G.eval (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I))).im := by
  have h1 : (((slicePolyR G θ h).eval x : ℝ) : ℂ) = (slicePolyC G θ h).eval (x : ℂ) := by
    rw [← slicePolyR_map G θ h, Polynomial.eval_map]
    simpa using (Polynomial.hom_eval₂ (slicePolyR G θ h) (RingHom.id ℝ) (algebraMap ℝ ℂ) x)
  rw [slicePolyC_eval_real] at h1
  exact Complex.ofReal_injective h1

private lemma slicePolyC_derivative (G : ℂ[X]) (θ h : ℝ) :
    (slicePolyC G θ h).derivative =
      slicePolyC (C (Complex.exp ((θ : ℂ) * Complex.I)) * G.derivative) θ h := by
  apply Polynomial.funext
  intro w
  unfold slicePolyC
  rw [Polynomial.derivative_C_mul, Polynomial.derivative_sub,
    Polynomial.derivative_comp, Polynomial.derivative_comp]
  have hst : star (w - (h : ℂ) * Complex.I) = star w + (h : ℂ) * Complex.I := by
    simp [star_sub, star_mul, Complex.conj_ofReal, Complex.conj_I]; ring
  simp only [Polynomial.derivative_add, Polynomial.derivative_sub, Polynomial.derivative_X,
    Polynomial.derivative_C, add_zero, sub_zero, eval_mul, eval_C, eval_sub, eval_comp,
    eval_add, eval_X, one_mul, polyConj_derivative, rotPoly_derivative_eval,
    polyConj_eval, rotPoly_eval, hst]

private lemma slicePolyR_derivative (G : ℂ[X]) (θ h : ℝ) :
    (slicePolyR G θ h).derivative =
      slicePolyR (C (Complex.exp ((θ : ℂ) * Complex.I)) * G.derivative) θ h := by
  apply Polynomial.map_injective (algebraMap ℝ ℂ) (algebraMap ℝ ℂ).injective
  rw [← Polynomial.derivative_map, slicePolyR_map, slicePolyC_derivative, ← slicePolyR_map]

private lemma slicePolyR_iterate_derivative (G : ℂ[X]) (θ h : ℝ) :
    ∀ k : ℕ, (Polynomial.derivative^[k] (slicePolyR G θ h)) =
      slicePolyR
        (C (Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I)) * (Polynomial.derivative^[k] G)) θ h := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, slicePolyR_derivative]
    congr 1
    rw [Polynomial.derivative_C_mul, ← mul_assoc, ← C_mul, ← Complex.exp_add,
      Function.iterate_succ_apply']
    congr 2
    push_cast; ring

private lemma slicePolyR_iterate_derivative_eval (G : ℂ[X]) (θ h : ℝ) (k : ℕ) (x : ℝ) :
    ((Polynomial.derivative^[k] (slicePolyR G θ h))).eval x =
      (Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I) *
        (Polynomial.derivative^[k] G).eval
          (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I))).im := by
  rw [slicePolyR_iterate_derivative, slicePolyR_eval]
  simp [eval_mul, eval_C]

private lemma real_poly_roots_card_le (p : ℝ[X]) (hp : p ≠ 0) :
    ({x : ℝ | p.eval x = 0}).Finite ∧ ({x : ℝ | p.eval x = 0}).ncard ≤ p.natDegree := by
  have hfin : ({x : ℝ | p.eval x = 0}).Finite := by
    refine (p.roots.toFinset.finite_toSet).subset fun x hx => ?_
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hp]
    exact hx
  refine ⟨hfin, ?_⟩
  rw [Set.ncard_eq_toFinset_card _ hfin]
  calc (hfin.toFinset).card ≤ p.roots.toFinset.card := by
        apply Finset.card_le_card
        intro x hx
        rw [Set.Finite.mem_toFinset] at hx
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hp]
        exact hx
    _ ≤ p.roots.card := Multiset.toFinset_card_le _
    _ ≤ p.natDegree := Polynomial.card_roots' p

private lemma real_poly_roots_ncard_le_derivative_succ (q : ℝ[X]) (hq' : q.derivative ≠ 0) :
    ({x : ℝ | q.eval x = 0}).ncard ≤ ({x : ℝ | q.derivative.eval x = 0}).ncard + 1 := by
  have hq : q ≠ 0 := by
    intro h0; rw [h0, Polynomial.derivative_zero] at hq'; exact hq' rfl
  have hfin_q := (real_poly_roots_card_le q hq).1
  have hfin_q' := (real_poly_roots_card_le q.derivative hq').1
  let S : Finset ℝ := hfin_q.toFinset
  have hScard : ({x : ℝ | q.eval x = 0}).ncard = S.card := Set.ncard_eq_toFinset_card _ hfin_q
  rw [hScard]
  by_cases hS0 : S.card = 0
  · omega
  let e : Fin S.card ↪o ℝ := S.orderEmbOfFin rfl
  have he_root : ∀ i : Fin S.card, q.eval (e i) = 0 := fun i =>
    (Set.Finite.mem_toFinset hfin_q).mp (S.orderEmbOfFin_mem rfl i)
  have hrolle : ∀ i : Fin (S.card - 1),
      ∃ c ∈ Set.Ioo (e ⟨i.val, by omega⟩) (e ⟨i.val + 1, by omega⟩),
        q.derivative.eval c = 0 := by
    intro i
    have hlt : e ⟨i.val, by omega⟩ < e ⟨i.val + 1, by omega⟩ :=
      e.strictMono (show (⟨i.val, by omega⟩ : Fin S.card) < ⟨i.val + 1, by omega⟩ by
        simp [Fin.lt_def])
    have heq : q.eval (e ⟨i.val, by omega⟩) = q.eval (e ⟨i.val + 1, by omega⟩) := by
      rw [he_root, he_root]
    obtain ⟨c, hcIoo, hderiv⟩ := exists_deriv_eq_zero hlt q.continuous.continuousOn heq
    refine ⟨c, hcIoo, ?_⟩
    rw [Polynomial.deriv] at hderiv
    exact hderiv
  choose c hcIoo hc0 using hrolle
  have hc_inj : Function.Injective c := by
    intro i j hij
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : e ⟨i.val + 1, by omega⟩ ≤ e ⟨j.val, by omega⟩ :=
        e.monotone (show (⟨i.val + 1, by omega⟩ : Fin S.card) ≤ ⟨j.val, by omega⟩ by
          exact hlt)
      linarith [(hcIoo i).2, (hcIoo j).1]
    · have hle : e ⟨j.val + 1, by omega⟩ ≤ e ⟨i.val, by omega⟩ :=
        e.monotone (show (⟨j.val + 1, by omega⟩ : Fin S.card) ≤ ⟨i.val, by omega⟩ by
          exact hgt)
      linarith [(hcIoo j).2, (hcIoo i).1]
  have hsub : Set.range c ⊆ {x : ℝ | q.derivative.eval x = 0} := by
    rintro _ ⟨i, rfl⟩; exact hc0 i
  have hcard_range : (Set.range c).ncard = S.card - 1 := by
    rw [Set.ncard_range_of_injective hc_inj, Nat.card_eq_fintype_card, Fintype.card_fin]
  have hle : S.card - 1 ≤ ({x : ℝ | q.derivative.eval x = 0}).ncard := by
    rw [← hcard_range]
    exact Set.ncard_le_ncard hsub hfin_q'
  omega

private lemma real_poly_natDegree_lt_of_iterate_derivative_eq_zero (p : ℝ[X]) (k : ℕ)
    (hp : p ≠ 0) (hk : Polynomial.derivative^[k] p = 0) : p.natDegree < k := by
  induction k generalizing p with
  | zero => exact absurd hk hp
  | succ k ih =>
    rw [Function.iterate_succ_apply] at hk
    by_cases hp' : p.derivative = 0
    · have hdeg0 : p.natDegree = 0 := Polynomial.derivative_eq_zero.mp hp'
      omega
    · have hlt := ih p.derivative hp' hk
      have hdeg_deriv : p.derivative.natDegree = p.natDegree - 1 := Polynomial.natDegree_derivative p
      omega

private lemma real_poly_roots_ncard_le_iterate_derivative (p : ℝ[X]) (k : ℕ) :
    ({x : ℝ | p.eval x = 0}).ncard ≤
      ({x : ℝ | (Polynomial.derivative^[k] p).eval x = 0}).ncard + k := by
  by_cases hp : p = 0
  · subst hp
    have huniv : ({x : ℝ | (0 : ℝ[X]).eval x = 0} : Set ℝ) = Set.univ := by
      ext x; simp
    rw [huniv, Set.Infinite.ncard Set.infinite_univ]
    exact Nat.zero_le _
  by_cases hpk : Polynomial.derivative^[k] p = 0
  · have hdeg := real_poly_natDegree_lt_of_iterate_derivative_eq_zero p k hp hpk
    have hcard := (real_poly_roots_card_le p hp).2
    omega
  · induction k with
    | zero => simp
    | succ k ih =>
      have hpk' : Polynomial.derivative^[k] p ≠ 0 := by
        intro h0
        rw [Function.iterate_succ_apply', h0, Polynomial.derivative_zero] at hpk
        exact hpk rfl
      have h1 := ih hpk'
      have h2 := real_poly_roots_ncard_le_derivative_succ (Polynomial.derivative^[k] p)
        (by rw [← Function.iterate_succ_apply' Polynomial.derivative k p]; exact hpk)
      rw [← Function.iterate_succ_apply' Polynomial.derivative k p] at h2
      dsimp only [Nat.succ_eq_add_one] at h2
      omega

end Erdos114RolleAux

private theorem iterated_rolle_slice :
    ∀ n k : ℕ, k ≤ n → ∀ G : ℂ[X], ∀ θ h : ℝ,
      ((n - k : ℕ) : ℝ) -
          (({x : ℝ | (Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I) *
            (C (n.descFactorial k : ℂ)⁻¹ * (Polynomial.derivative^[k] G)).eval
              (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I))).im = 0}).ncard :
            ℝ) ≤
        (n : ℝ) - (({x : ℝ | (G.eval (Complex.exp ((θ : ℂ) * Complex.I) *
            ((x : ℂ) + (h : ℂ) * Complex.I))).im = 0}).ncard : ℝ) := by
  intro n k hk G θ h
  let p : Polynomial ℝ := Erdos114RolleAux.slicePolyR G θ h
  have hset0 :
      {x : ℝ | (G.eval (Complex.exp ((θ : ℂ) * Complex.I) *
        ((x : ℂ) + (h : ℂ) * Complex.I))).im = 0} =
      {x : ℝ | p.eval x = 0} := by
    ext x
    simp [p, Erdos114RolleAux.slicePolyR_eval]
  have hdf_pos : 0 < n.descFactorial k := Nat.descFactorial_pos.mpr hk
  have hdf_ne : (n.descFactorial k : ℝ)⁻¹ ≠ 0 :=
    inv_ne_zero (Nat.cast_ne_zero.mpr hdf_pos.ne')
  have hsetk :
      {x : ℝ | (Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I) *
        (Polynomial.C (n.descFactorial k : ℂ)⁻¹ * (Polynomial.derivative^[k] G)).eval
          (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I))).im = 0} =
      {x : ℝ | (Polynomial.derivative^[k] p).eval x = 0} := by
    ext x
    simp only [Set.mem_ofPred_eq, Polynomial.eval_mul, Polynomial.eval_C]
    rw [Erdos114RolleAux.slicePolyR_iterate_derivative_eval]
    have hmul :
        Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I) *
          ((n.descFactorial k : ℂ)⁻¹ *
            (Polynomial.derivative^[k] G).eval
              (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I))) =
        (((n.descFactorial k : ℝ)⁻¹ : ℝ) : ℂ) *
          (Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I) *
            (Polynomial.derivative^[k] G).eval
              (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I))) := by
      push_cast; ring
    rw [hmul, Complex.im_ofReal_mul]
    exact mul_eq_zero_iff_left hdf_ne
  rw [hset0, hsetk]
  have hcard : ({x : ℝ | p.eval x = 0}).ncard ≤
      ({x : ℝ | (Polynomial.derivative^[k] p).eval x = 0}).ncard + k :=
    Erdos114RolleAux.real_poly_roots_ncard_le_iterate_derivative p k
  have hcard_real : (({x : ℝ | p.eval x = 0}).ncard : ℝ) ≤
      (({x : ℝ | (Polynomial.derivative^[k] p).eval x = 0}).ncard : ℝ) + (k : ℝ) := by
    exact_mod_cast hcard
  have hsub : ((n - k : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) := Nat.cast_sub hk
  linarith


private lemma disk_chain_key {a c W e : ℝ} {L X : ℝ≥0∞} (hc : 0 ≤ c) (hW : 0 ≤ W) (he : 0 < e)
    (hL : L ≤ ENNReal.ofReal c) (hX : X = ENNReal.ofReal W)
    (h : ENNReal.ofReal a ≤ L + X + ENNReal.ofReal e) : a - W ≤ c + e := by
  subst hX
  have h' : ENNReal.ofReal a ≤ ENNReal.ofReal (c + W + e) := by
    rw [ENNReal.ofReal_add (by linarith) he.le, ENNReal.ofReal_add hc hW]
    exact h.trans (by gcongr)
  have := (ENNReal.ofReal_le_ofReal_iff (by linarith)).1 h'
  linarith

/-- Crofton on the disk: the sampled slice count inside `|z| ≤ T` integrates to `W(T)`. -/
def H1 : Prop :=
  ∀ n k : ℕ, 1 ≤ k → k + 2 ≤ n →
    ∀ G : ℂ[X], G.Monic → G.natDegree = n → G.coeff (n - 1) = 0 →
      ∀ ξ : Fin (n - k) → ℂ,
        (List.ofFn ξ : Multiset ℂ) =
          (C (n.descFactorial k : ℂ)⁻¹ * (Polynomial.derivative^[k] G)).roots →
      ∀ T : ℝ, 0 ≤ T →
        ENNReal.ofReal (1 / 2) * (∫⁻ θ in Set.Ioo (0 : ℝ) π, ∫⁻ h : ℝ,
          ENNReal.ofReal (({x : ℝ | (Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I) *
            (C (n.descFactorial k : ℂ)⁻¹ * (Polynomial.derivative^[k] G)).eval
              (Complex.exp ((θ : ℂ) * Complex.I) *
                ((x : ℂ) + (h : ℂ) * Complex.I))).im = 0 ∧ x ^ 2 + h ^ 2 ≤ T ^ 2}).ncard : ℝ)) =
          ENNReal.ofReal (1 / 2 * (∫ z in Metric.closedBall (0 : ℂ) T, ‖∑ j, (z - ξ j)⁻¹‖ *
            (1 / (k : ℝ) * ∑ j : Fin k, |Real.sin (((k : ℝ) * Complex.arg (∑ i, (z - ξ i)⁻¹) -
              Complex.arg (∏ i, (z - ξ i)) + ((j : ℕ) : ℝ) * π) / (k : ℝ))|)))

/-- Tail count: `2 m T` is at most the slice deficit plus the disk count, up to `ε`. -/
def H2 : Prop :=
  ∀ n k : ℕ, 1 ≤ k → k + 2 ≤ n →
    ∀ G : ℂ[X], G.Monic → G.natDegree = n → G.coeff (n - 1) = 0 →
      ∀ ξ : Fin (n - k) → ℂ,
        (List.ofFn ξ : Multiset ℂ) =
          (C (n.descFactorial k : ℂ)⁻¹ * (Polynomial.derivative^[k] G)).roots →
      ∀ ε : ℝ, 0 < ε → ∃ T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
        ENNReal.ofReal (2 * ((n - k : ℕ) : ℝ) * T) ≤
          ENNReal.ofReal (1 / 2) * (∫⁻ θ in Set.Ioo (0 : ℝ) π, ∫⁻ h : ℝ,
            ENNReal.ofReal (((n - k : ℕ) : ℝ) -
              (({x : ℝ | (Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I) *
                (C (n.descFactorial k : ℂ)⁻¹ * (Polynomial.derivative^[k] G)).eval
                  (Complex.exp ((θ : ℂ) * Complex.I) *
                    ((x : ℂ) + (h : ℂ) * Complex.I))).im = 0}).ncard : ℝ))) +
          ENNReal.ofReal (1 / 2) * (∫⁻ θ in Set.Ioo (0 : ℝ) π, ∫⁻ h : ℝ,
            ENNReal.ofReal (({x : ℝ | (Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I) *
              (C (n.descFactorial k : ℂ)⁻¹ * (Polynomial.derivative^[k] G)).eval
                (Complex.exp ((θ : ℂ) * Complex.I) *
                  ((x : ℂ) + (h : ℂ) * Complex.I))).im = 0 ∧ x ^ 2 + h ^ 2 ≤ T ^ 2}).ncard : ℝ)) +
          ENNReal.ofReal ε

/-- Angular mean: the planar root energy is bounded from above by `2 m T - M(T) + ε`. -/
def H3 : Prop :=
  ∀ n k : ℕ, 1 ≤ k → k + 2 ≤ n →
    ∀ G : ℂ[X], G.Monic → G.natDegree = n → G.coeff (n - 1) = 0 →
      ∀ ξ : Fin (n - k) → ℂ,
        (List.ofFn ξ : Multiset ℂ) =
          (C (n.descFactorial k : ℂ)⁻¹ * (Polynomial.derivative^[k] G)).roots →
      ∀ ε : ℝ, 0 < ε → ∃ T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
        ENNReal.ofReal (1 / π) *
            ∫⁻ z : ℂ, ENNReal.ofReal ((∑ j, ‖(z - ξ j)⁻¹‖) - ‖∑ j, (z - ξ j)⁻¹‖) ≤
          ENNReal.ofReal (2 * ((n - k : ℕ) : ℝ) * T -
            1 / π * (∫ z in Metric.closedBall (0 : ℂ) T, ‖∑ j, (z - ξ j)⁻¹‖) + ε)

/-- Fourier quadrature error: `W(T) - M(T) ≤ R E_{n,k}` for every radius `T ≥ 0`. -/
def H4 : Prop :=
  ∀ n k : ℕ, 1 ≤ k → k + 2 ≤ n →
    ∀ G : ℂ[X], G.Monic → G.natDegree = n → G.coeff (n - 1) = 0 →
      ∀ ξ : Fin (n - k) → ℂ,
        (List.ofFn ξ : Multiset ℂ) =
          (C (n.descFactorial k : ℂ)⁻¹ * (Polynomial.derivative^[k] G)).roots →
      ∀ R : ℝ, (∀ i, ‖ξ i‖ ≤ R) → ∀ T : ℝ, 0 ≤ T →
        1 / 2 * (∫ z in Metric.closedBall (0 : ℂ) T, ‖∑ j, (z - ξ j)⁻¹‖ *
            (1 / (k : ℝ) * ∑ j : Fin k, |Real.sin (((k : ℝ) * Complex.arg (∑ i, (z - ξ i)⁻¹) -
              Complex.arg (∏ i, (z - ξ i)) + ((j : ℕ) : ℝ) * π) / (k : ℝ))|)) ≤
          1 / π * (∫ z in Metric.closedBall (0 : ℂ) T, ‖∑ j, (z - ξ j)⁻¹‖) +
            R * (2 * π * ((n - k : ℕ) : ℝ) *
              (1 / ((k : ℝ) * sin (π / (2 * (k : ℝ)))) - 2 / π +
                4 * (2 / π - 1 / ((k : ℝ) * tan (π / (2 * (k : ℝ))))) /
                  (2 * (n : ℝ) - 1) * (95 / 117 : ℝ) ^ n))

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H4_R1.H2 := by
  intro h1 h2 h3 h4 n k _ _ hk2 hkn G hmon hdeg hcoef c hc hslice ξ hξ R hR
  have hΛ :
      ENNReal.ofReal (1 / 2) * ∫⁻ θ in Set.Ioo (0 : ℝ) π, ∫⁻ h : ℝ,
        ENNReal.ofReal (((n - k : ℕ) : ℝ) -
          (({x : ℝ | (Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I) *
            (C (n.descFactorial k : ℂ)⁻¹ * (Polynomial.derivative^[k] G)).eval
              (Complex.exp ((θ : ℂ) * Complex.I) *
                ((x : ℂ) + (h : ℂ) * Complex.I))).im = 0}).ncard : ℝ)) ≤
        ENNReal.ofReal c := by
    have hmono := lintegral_mono (μ := (volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) π))
      (fun θ => lintegral_mono (μ := (volume : Measure ℝ))
        (fun h => ENNReal.ofReal_le_ofReal (iterated_rolle_slice n k (by omega) G θ h)))
    exact (mul_le_mul_of_nonneg_left hmono zero_le).trans hslice
  have hstep1 : ∀ ε : ℝ, 0 < ε → ∃ T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
      2 * ((n - k : ℕ) : ℝ) * T -
        1 / 2 * (∫ z in Metric.closedBall (0 : ℂ) T, ‖∑ j, (z - ξ j)⁻¹‖ *
          (1 / (k : ℝ) * ∑ j : Fin k, |Real.sin (((k : ℝ) * Complex.arg (∑ i, (z - ξ i)⁻¹) -
            Complex.arg (∏ i, (z - ξ i)) + ((j : ℕ) : ℝ) * π) / (k : ℝ))|)) ≤ c + ε := by
    intro ε hε
    obtain ⟨T₀, hT₀⟩ := h2 n k (by omega) (by omega) G hmon hdeg hcoef ξ hξ ε hε
    refine ⟨max T₀ 0, fun T hT => ?_⟩
    have hB := hT₀ T (le_trans (le_max_left _ _) hT)
    have hW := h1 n k (by omega) (by omega) G hmon hdeg hcoef ξ hξ T (le_trans (le_max_right _ _) hT)
    refine disk_chain_key hc ?_ hε hΛ hW hB
    refine mul_nonneg (by norm_num) (setIntegral_nonneg measurableSet_closedBall fun z _ => ?_)
    positivity

  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  have hε2 : (0 : ℝ) < (ε : ℝ) / 2 := half_pos (NNReal.coe_pos.mpr hε)
  obtain ⟨T₁, hT₁⟩ := hstep1 _ hε2
  obtain ⟨T₂, hT₂⟩ := h3 n k (by omega) (by omega) G hmon hdeg hcoef ξ hξ _ hε2
  have hA := hT₁ (max (max T₁ T₂) 0) (le_max_of_le_left (le_max_left _ _))
  have hB := hT₂ (max (max T₁ T₂) 0) (le_max_of_le_left (le_max_right _ _))
  have hC := h4 n k (by omega) (by omega) G hmon hdeg hcoef ξ hξ R hR (max (max T₁ T₂) 0)
    (le_max_right _ _)
  rw [← ENNReal.ofReal_coe_nnreal]
  have key : ∀ a W M X e : ℝ, a - W ≤ c + e / 2 → W ≤ M + X → a - M + e / 2 ≤ c + X + e := by
    intro a W M X e h₁ h₂
    linarith
  refine hB.trans ((ENNReal.ofReal_le_ofReal ?_).trans ENNReal.ofReal_add_le)
  exact key _ _ _ _ _ hA hC

end OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H4_R1_H2_R1
