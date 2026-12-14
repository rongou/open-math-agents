import OMAStatements.S_mo_161453

open OMA.S_mo_161453

namespace OMA.P_mo_161453

lemma inverses (y : V) (u v : ℝ) (hd : detG y u v ≠ 0) (a : V) :
    G y u v (H y u v a) = a ∧ H y u v (G y u v a) = a := by
  constructor <;> apply Prod.ext <;> simp only [G, H, dot] <;>
    field_simp [hd] <;> simp only [detG, dot] <;> ring

lemma positiveG (y : V) (u v : ℝ) (hu : 0 < u) (hr : 0 < radial y u v)
    (hd : 0 < detG y u v) (a : V) (ha : a ≠ 0) : 0 < dot (G y u v a) a := by
  let A := u + v * y.1^2
  have hA : 0 < A := by
    dsimp [A]
    by_cases hv : 0 ≤ v
    · linarith [mul_nonneg hv (sq_nonneg y.1)]
    · unfold radial energy dot at hr
      nlinarith [mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hv) (sq_nonneg y.2)]
  by_cases h : a.2 = 0
  · have ha1 : a.1 ≠ 0 := fun h1 => ha (Prod.ext h1 h)
    have he : dot (G y u v a) a = A * a.1^2 := by simp [G, dot, A, h]; ring
    rw [he]
    exact mul_pos hA (pow_pos (abs_pos.mpr ha1) 2 |>.trans_eq (sq_abs _))
  · have he : A * dot (G y u v a) a =
        (A * a.1 + v * y.1 * y.2 * a.2)^2 + detG y u v * a.2^2 := by
      simp only [A, G, dot, detG]
      ring
    have hs : 0 < a.2^2 := by positivity
    exact pos_of_mul_pos_right (he.symm ▸ add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos hd hs)) hA.le

lemma geometry (y : V) (u v : ℝ) (hu : 0 < u) (hr : 0 < radial y u v) :
    0 < detG y u v ∧
      (∀ a, G y u v (H y u v a) = a ∧ H y u v (G y u v a) = a) ∧
      (∀ a, a ≠ 0 → 0 < metric y u v a a) ∧
      (∀ a b, metric y u v a b = metric y u v b a ∧
        J y u v (J y u v a) = -a ∧
        metric y u v (J y u v a) (J y u v b) = metric y u v a b ∧
        metric y u v (J y u v a) b = dot a.1 b.2 - dot a.2 b.1) := by
  have hd : 0 < detG y u v := by
    have he : detG y u v = u * radial y u v := by unfold detG radial energy; ring
    rw [he]
    exact mul_pos hu hr
  have hi := inverses y u v hd.ne'
  have hg (a b : V) : dot (G y u v a) b = dot (G y u v b) a := by
    simp only [dot, G]; ring
  have hh (a b : V) : dot (H y u v a) b = dot (H y u v b) a := by
    simp only [dot, H]; ring
  have hn (a : V) : G y u v (-a) = -(G y u v a) := by
    apply Prod.ext <;> simp only [G, dot, Prod.fst_neg, Prod.snd_neg] <;> ring
  refine ⟨hd, hi, ?_, ?_⟩
  · intro a ha
    have pg (b : V) (hb : b ≠ 0) := positiveG y u v hu hr hd b hb
    have z : G y u v 0 = 0 := by simp [G, dot]
    have ph (b : V) (hb : b ≠ 0) : 0 < dot (H y u v b) b := by
      have hb' : H y u v b ≠ 0 := by
        intro h
        exact hb ((hi b).1.symm.trans (by rw [h, z]))
      simpa only [(hi b).1, dot, mul_comm] using pg (H y u v b) hb'
    by_cases h : a.1 = 0
    · have h₂ : a.2 ≠ 0 := fun h₂ => ha (Prod.ext h h₂)
      simpa [metric, h, z, dot] using ph a.2 h₂
    · by_cases h₂ : a.2 = 0
      · simpa [metric, h₂, dot] using pg a.1 h
      · exact add_pos (pg a.1 h) (ph a.2 h₂)
  · intro a b
    refine ⟨by unfold metric; rw [hg a.1 b.1, hh a.2 b.2], ?_, ?_, ?_⟩
    · change (-(H y u v (G y u v a.1)), G y u v (-(H y u v a.2))) = -a
      rw [(hi a.1).2, hn, (hi a.2).1]
      rfl
    · simp only [metric, J, hn, (hi a.2).1, (hi a.1).2]
      rw [hg a.1 b.1, hh a.2 b.2]
      simp only [dot, Prod.fst_neg, Prod.snd_neg]
      ring
    · simp only [metric, J, hn, (hi a.2).1, (hi a.1).2, dot, Prod.fst_neg, Prod.snd_neg]
      ring

lemma lineD (x a : ℝ) : HasDerivAt (fun s : ℝ => x + s*a) a 0 := by
  simpa using ((hasDerivAt_id' (x := (0 : ℝ))).mul_const a).const_add x

lemma energyD (y a : V) :
    HasDerivAt (fun s : ℝ => energy (y + s • a)) (dot y a) 0 := by
  have h₁ := lineD y.1 a.1
  have h₂ := lineD y.2 a.2
  change HasDerivAt (fun s : ℝ => ((y.1+s*a.1)*(y.1+s*a.1) +
    (y.2+s*a.2)*(y.2+s*a.2))/2) (dot y a) 0
  convert ((h₁.fun_mul h₁).add (h₂.fun_mul h₂)).div_const 2 using 1 <;>
    first | rfl | simp [dot] <;> ring

lemma columnD (f g : ℝ → ℝ) (y a b : V) (d e : ℝ)
    (hf : HasDerivAt f d (energy y)) (hg : HasDerivAt g e (energy y)) :
    along (column f g b) y a =
      (d * dot y a * b.1 + (e * dot y a * dot y b + g (energy y) * dot a b) * y.1
        + g (energy y) * dot y b * a.1,
       d * dot y a * b.2 + (e * dot y a * dot y b + g (energy y) * dot a b) * y.2
        + g (energy y) * dot y b * a.2) := by
  have h₁ := lineD y.1 a.1
  have h₂ := lineD y.2 a.2
  have hdot := (h₁.mul_const b.1).add (h₂.mul_const b.2)
  have hf' := hf.comp_of_eq 0 (energyD y a) (by simp)
  have hg' := hg.comp_of_eq 0 (energyD y a) (by simp)
  have h := (((hf'.mul_const b.1).add ((hg'.fun_mul hdot).fun_mul h₁)).prodMk
    ((hf'.mul_const b.2).add ((hg'.fun_mul hdot).fun_mul h₂))).deriv
  simpa [along, column, G, dot, Function.comp_def, add_assoc] using h

lemma bracketEq (f g : ℝ → ℝ) (y : V) (d e : ℝ)
    (hf : HasDerivAt f d (energy y)) (hg : HasDerivAt g e (energy y)) :
    let k := f (energy y) * d + g (energy y) * (2 * energy y * d - f (energy y))
    bracket f g y = (-y.2 * k, y.1 * k) := by
  dsimp only
  unfold bracket
  rw [columnD f g _ _ _ d e hf hg, columnD f g _ _ _ d e hf hg]
  apply Prod.ext <;> simp only [column, G, dot, Prod.fst_sub, Prod.snd_sub, energy] <;> ring

end OMA.P_mo_161453

open OMA.P_mo_161453

theorem OMA.solution : type_of% @OMA.S_mo_161453.main := by
  refine ⟨geometry, ?_, ?_, ?_, ?_⟩
  · intro f g y d e hf hg hu
    rw [bracketEq f g y d e hf hg]
    set u := f (energy y)
    set q := 2 * energy y * d - u
    set k := u * d + g (energy y) * q
    change ((-y.2 * k, y.1 * k) = 0 ↔ y = 0 ∨
      (q ≠ 0 ∧ g (energy y) = -u*d/q))
    by_cases hy : y = 0
    · simp [hy]
    have hk : ((-y.2 * k, y.1 * k) : V) = 0 ↔ k = 0 := by
      constructor
      · intro h
        by_contra hn
        have h₁ := (mul_eq_zero.mp (congrArg Prod.snd h)).resolve_right hn
        have h₂ := (mul_eq_zero.mp (congrArg Prod.fst h)).resolve_right hn
        exact hy (Prod.ext h₁ (neg_eq_zero.mp h₂))
      · intro h
        simp [h]
    rw [hk, or_iff_right hy]
    constructor
    · intro h
      have hq : q ≠ 0 := by
        intro hq
        have hud : u * d = 0 := by simpa [k, hq] using h
        have hdz := (mul_eq_zero.mp hud).resolve_left hu.ne'
        have hqu : q = -u := by simp [q, hdz]
        linarith
      exact ⟨hq, (eq_div_iff hq).mpr (by dsimp [k] at h; linarith)⟩
    · rintro ⟨hq, hv⟩
      have h := (eq_div_iff hq).mp hv
      dsimp only [k]
      linarith
  · intro f y d v hf hu hq hv
    let u := f (energy y)
    let q := 2 * energy y * d - u
    change 0 < u at hu
    change q ≠ 0 at hq
    change v = -u*d/q at hv
    have hr : radial y u v = -u^2/q := by
      rw [radial, hv]
      field_simp [hq]
      dsimp [q]
      ring
    have hd : detG y u v = -u^3/q := by
      have he : detG y u v = u * radial y u v := by unfold detG radial energy; ring
      rw [he, hr]
      ring
    have hdn : detG y u v ≠ 0 := by rw [hd]; exact div_ne_zero (neg_ne_zero.mpr (pow_ne_zero 3 hu.ne')) hq
    have hi := inverses y u v hdn
    refine ⟨?_, ?_, ?_, ?_⟩
    · change (0 < radial y u v ↔ 2 * energy y * d < u)
      have hn : -u^2 < 0 := neg_lt_zero.mpr (pow_pos hu 2)
      rw [hr, div_pos_iff]
      simp [hn, not_lt_of_gt hn, q, sub_neg]
    · intro a
      have hf' := hf.comp_of_eq 0 (energyD y a) (by simp)
      have h₁ := (lineD y.1 a.1).fun_div hf' (by simpa [u] using hu.ne')
      have h₂ := (lineD y.2 a.2).fun_div hf' (by simpa [u] using hu.ne')
      convert h₁.prodMk h₂ using 1
      · rfl
      · simp only [Function.comp_def, zero_add, zero_mul, add_zero, zero_smul]
        change H y u v a = ((a.1*u-y.1*(d*dot y a))/u^2, (a.2*u-y.2*(d*dot y a))/u^2)
        apply Prod.ext <;> simp only [H, dot] <;> rw [hd, hv] <;>
          field_simp [hu.ne', hq] <;> simp only [q, energy, dot] <;> ring
    · refine ⟨?_, ?_⟩
      · intro a b h
        have h₁ := congrArg Prod.fst h
        have h₂ := congrArg (G y u v) (congrArg Prod.snd h)
        change G y u v (H y u v a.2) = G y u v (H y u v b.2) at h₂
        rw [(hi a.2).1, (hi b.2).1] at h₂
        exact Prod.ext h₁ h₂
      · intro b
        exact ⟨(b.1, G y u v b.2), Prod.ext rfl (hi b.2).2⟩
    · intro a
      exact Prod.ext rfl (hi a.1).2
  · intro y
    have ht : 2 * energy y = y.1^2 + y.2^2 := by unfold energy dot; ring
    refine ⟨by simpa using (hasDerivAt_id' (x := energy y)).const_mul 2, ht, ?_, ?_⟩
    · rintro rfl
      norm_num [energy, dot]
    · intro hy
      have hp : 0 < 2 * energy y := by
        rw [ht]
        by_cases h₁ : y.1 = 0
        · have : y.2 ≠ 0 := fun h₂ => hy (Prod.ext h₁ h₂)
          simpa [h₁] using (show 0 < y.2^2 by positivity)
        · positivity
      have hn : 2 * energy y * 2 - 2 * energy y ≠ 0 := by linarith
      refine ⟨hn, ?_, ?_, ?_⟩
      · have he : energy y ≠ 0 := by linarith
        unfold prescription
        field_simp [hn, he] <;> ring
      · unfold radial
        linarith
      · unfold radial
        ring
  · intro y
    refine ⟨hasDerivAt_const _ _ , by simp [prescription], by norm_num [radial], ?_, ?_⟩
    · funext a
      simp [J, standard, G, H, detG]
    · intro a b
      simp [metric, G, H, detG]
