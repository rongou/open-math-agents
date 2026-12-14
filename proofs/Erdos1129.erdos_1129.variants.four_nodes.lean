import FormalConjectures.ErdosProblems.«1129»

namespace Erdos1129S
open Erdos1129

private lemma coords (x : Fin 4 → ℝ) : x = ![x 0, x 1, x 2, x 3] := by funext i; fin_cases i <;> rfl

private lemma strict4 {a b : ℝ} (ha : -1 < a) (hab : a < b) (hb : b < 1) :
    StrictMono (![(-1 : ℝ), a, b, 1] : Fin 4 → ℝ) := fun i j hij => by fin_cases i <;> fin_cases j <;> norm_num at * <;> linarith

private lemma le_const (x : Fin 4 → ℝ) {z : ℝ} (hz : z ∈ Set.Icc (-1 : ℝ) 1) :
    lebesgueFunction x z ≤ lebesgueConstant x :=
  le_csSup (isCompact_Icc.image (by unfold lebesgueFunction; fun_prop : Continuous (lebesgueFunction x))).bddAbove ⟨z, hz, rfl⟩

private noncomputable def fv (a b z : ℝ) : Fin 4 → ℝ :=
  ![(z - a) * (z - b) * (1 - z) / (2 * (1 + a) * (1 + b)),
    (1 - z ^ 2) * (b - z) / ((b - a) * (1 - a ^ 2)),
    (1 - z ^ 2) * (z - a) / ((b - a) * (1 - b ^ 2)),
    (z - a) * (z - b) * (z + 1) / (2 * (1 - a) * (1 - b))]

private lemma eval_can (a b z : ℝ) (ha : -1 < a) (hab : a < b) (hb : b < 1) (i : Fin 4) :
    (Lagrange.basis Finset.univ (![(-1 : ℝ), a, b, 1] : Fin 4 → ℝ) i).eval z = fv a b z i := by
  have h1 : (Lagrange.basis Finset.univ (![(-1 : ℝ), a, b, 1] : Fin 4 → ℝ) i).eval z =
      ∏ j ∈ Finset.univ.erase i, (z - (![(-1 : ℝ), a, b, 1] : Fin 4 → ℝ) j) / ((![(-1 : ℝ), a, b, 1] : Fin 4 → ℝ) i - (![(-1 : ℝ), a, b, 1] : Fin 4 → ℝ) j) := by
    simp only [Lagrange.basis, Lagrange.basisDivisor, Polynomial.eval_prod, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X]
    exact Finset.prod_congr rfl fun _ _ => (div_eq_inv_mul _ _).symm
  rw [h1, show Finset.univ.erase i = Finset.univ.filter (· ≠ i) by ext; simp, Finset.prod_filter, Fin.prod_univ_four]
  have ha1 : 0 < 1 - a := by linarith
  have ha2 : 0 < 1 + a := by linarith
  have hb1 : 0 < 1 - b := by linarith
  have hb2 : 0 < 1 + b := by linarith
  have hsqA : 1 - a ^ 2 ≠ 0 := by nlinarith
  have hsqB : 1 - b ^ 2 ≠ 0 := by nlinarith
  fin_cases i <;> norm_num [fv, Fin.ext_iff, Matrix.cons_val_two, Matrix.cons_val_three] <;>
    field_simp (disch := first | assumption | positivity | linarith) <;> ring

private lemma pieces (a b z : ℝ) (ha : -1 < a) (hab : a < b) (hb : b < 1) (hz : z ∈ Set.Icc (-1 : ℝ) 1) :
    (z ≤ a → lebesgueFunction ![(-1 : ℝ), a, b, 1] z = 1 + 2 * ((1 - z ^ 2) * (a - z) / ((b - a) * (1 - b ^ 2)))) ∧
    (a ≤ z → z ≤ b → lebesgueFunction ![(-1 : ℝ), a, b, 1] z = 1 + 2 * ((z - a) * (b - z) * (1 + a * b + (a + b) * z) / ((1 - a ^ 2) * (1 - b ^ 2)))) ∧
    (b ≤ z → lebesgueFunction ![(-1 : ℝ), a, b, 1] z = 1 + 2 * ((1 - z ^ 2) * (z - b) / ((b - a) * (1 - a ^ 2)))) := by
  let A := fv a b z 0; let B := fv a b z 1; let C := fv a b z 2; let D := fv a b z 3
  have hsum : A + B + C + D = 1 := by
    have h := congrArg (Polynomial.eval z) (Lagrange.sum_basis (strict4 ha hab hb).injective.injOn Finset.univ_nonempty)
    simpa only [Polynomial.eval_add, Polynomial.eval_one, Fin.sum_univ_four, eval_can a b z ha hab hb] using h
  have hl := hz.1; have hr := hz.2
  have hzsq : 0 ≤ 1 - z ^ 2 := by nlinarith [mul_nonneg (show 0 ≤ 1 - z by linarith) (show 0 ≤ 1 + z by linarith)]
  have ha1 : 0 < 1 - a := by linarith
  have ha2 : 0 < 1 + a := by linarith
  have hb1 : 0 < 1 - b := by linarith
  have hb2 : 0 < 1 + b := by linarith
  have hasq : 0 < 1 - a ^ 2 := by nlinarith
  have hbsq : 0 < 1 - b ^ 2 := by nlinarith
  have hg : 0 < b - a := by linarith
  have hBp (h : z ≤ b) : 0 ≤ B := div_nonneg (mul_nonneg hzsq (by linarith)) (by positivity)
  have hCp (h : a ≤ z) : 0 ≤ C := div_nonneg (mul_nonneg hzsq (by linarith)) (by positivity)
  have hAp (h : 0 ≤ (z - a) * (z - b)) : 0 ≤ A := div_nonneg (mul_nonneg h (by linarith)) (by positivity)
  have hDp (h : 0 ≤ (z - a) * (z - b)) : 0 ≤ D := div_nonneg (mul_nonneg h (by linarith)) (by positivity)
  have habs : lebesgueFunction ![(-1 : ℝ), a, b, 1] z = |A| + |B| + |C| + |D| := by
    unfold lebesgueFunction; simp only [eval_can a b z ha hab hb, Fin.sum_univ_four]; rfl
  rw [habs]; refine ⟨fun h => ?_, fun hza hzb => ?_, fun h => ?_⟩
  · have hp : 0 ≤ (z - a) * (z - b) := mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    have hC : C = -((1 - z ^ 2) * (a - z) / ((b - a) * (1 - b ^ 2))) := by
      change (1 - z ^ 2) * (z - a) / _ = _; rw [show z - a = -(a - z) by ring, mul_neg, neg_div]
    have hnC : C ≤ 0 := hC ▸ neg_nonpos.2 (div_nonneg (mul_nonneg hzsq (by linarith)) (by positivity))
    rw [abs_of_nonneg (hAp hp), abs_of_nonneg (hBp (by linarith)), abs_of_nonpos hnC, abs_of_nonneg (hDp hp)]; linarith only [hsum, hC]
  · have hp : (z - a) * (z - b) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    have hA : A ≤ 0 := div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hp (by linarith)) (by positivity)
    have hD : D ≤ 0 := div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hp (by linarith)) (by positivity)
    have hAD : A + D = -((z - a) * (b - z) * (1 + a * b + (a + b) * z) / ((1 - a ^ 2) * (1 - b ^ 2))) := by
      change (z - a) * (z - b) * (1 - z) / (2 * (1 + a) * (1 + b)) + (z - a) * (z - b) * (z + 1) / (2 * (1 - a) * (1 - b)) = _
      field_simp [ha1.ne', ha2.ne', hb1.ne', hb2.ne', hasq.ne', hbsq.ne']; ring
    rw [abs_of_nonpos hA, abs_of_nonneg (hBp hzb), abs_of_nonneg (hCp hza), abs_of_nonpos hD]; linarith only [hsum, hAD]
  · have hp : 0 ≤ (z - a) * (z - b) := mul_nonneg (by linarith) (by linarith)
    have hB : B = -((1 - z ^ 2) * (z - b) / ((b - a) * (1 - a ^ 2))) := by
      change (1 - z ^ 2) * (b - z) / _ = _; rw [show b - z = -(z - b) by ring, mul_neg, neg_div]
    have hnB : B ≤ 0 := hB ▸ neg_nonpos.2 (div_nonneg (mul_nonneg hzsq (by linarith)) (by positivity))
    rw [abs_of_nonneg (hAp hp), abs_of_nonpos hnB, abs_of_nonneg (hCp (by linarith)), abs_of_nonneg (hDp hp)]; linarith only [hsum, hB]

private noncomputable def prof (t z : ℝ) : ℝ := (1 - z ^ 2) * (z - t)

private lemma outer_ratio {t g s a b : ℝ} (ht : 0 < t) (ht' : t < 1 / 2) (hg : 0 < g) (hgt : g < t)
    (hst : t < s) (hs : s < 1) (ha : -t < a) (hb1 : g ≤ b) (hb2 : b < 1) :
    prof t s / (t * (1 - t ^ 2)) < (1 - s ^ 2) * (s + a) / (g * (1 - b ^ 2)) := by
  have hsp : 0 < 1 - s ^ 2 := by nlinarith
  have hbp : 0 < 1 - b ^ 2 := by nlinarith
  have htp : 0 < 1 - t ^ 2 := by nlinarith
  have hn : 0 ≤ prof t s := mul_nonneg hsp.le (by linarith)
  have hnlt : prof t s < (1 - s ^ 2) * (s + a) := mul_lt_mul_of_pos_left (by linarith) hsp
  have hd : g * (1 - b ^ 2) ≤ t * (1 - t ^ 2) := by
    have h1 : g * (1 - b ^ 2) ≤ g * (1 - g ^ 2) := mul_le_mul_of_nonneg_left (sub_le_sub_left (pow_le_pow_left₀ hg.le hb1 2) 1) hg.le
    have h2 : g * (1 - g ^ 2) ≤ t * (1 - t ^ 2) := by
      have : 0 ≤ 1 - (t ^ 2 + t * g + g ^ 2) := by nlinarith [pow_le_pow_left₀ ht.le ht'.le 2, pow_le_pow_left₀ hg.le (hgt.trans ht').le 2]
      nlinarith [mul_nonneg (show 0 ≤ t - g by linarith) this]
    exact h1.trans h2
  exact (div_lt_div_iff₀ (mul_pos ht htp) (mul_pos hg hbp)).2 ((mul_le_mul_of_nonneg_left hd hn).trans_lt (mul_lt_mul_of_pos_right hnlt (mul_pos ht htp)))

private lemma strict_cmp {t s a b : ℝ} (ha : -1 < a) (hab : a < b) (hb : b < 1) (ht : 0 < t) (ht' : t < 1 / 2)
    (hts : t < s) (hs : s < 1) (hmax : prof t s = 2 * t ^ 3) (hne : ¬ (a = -t ∧ b = t)) :
    (1 + t ^ 2) / (1 - t ^ 2) < lebesgueConstant (![(-1 : ℝ), a, b, 1] : Fin 4 → ℝ) := by
  let g := (b - a) / 2; let h := (a + b) / 2
  have hg : 0 < g := by dsimp [g]; linarith
  have htden : 0 < 1 - t ^ 2 := by nlinarith
  have htout : (1 + t ^ 2) / (1 - t ^ 2) = 1 + (2 * t ^ 3) / (t * (1 - t ^ 2)) := by field_simp [ht.ne', htden.ne']; ring
  by_cases hg_lt : g < t
  · have h2g : b - a = 2 * g := by dsimp [g]; ring
    by_cases hsum : 0 ≤ a + b
    · have hlow : -t < a := by dsimp [g] at hg_lt; linarith
      have hhigh : g ≤ b := by dsimp [g]; linarith
      have hz : -s ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
      have hbd : 0 < 1 - b ^ 2 := by nlinarith
      have hrat := outer_ratio ht ht' hg hg_lt hts hs hlow hhigh hb
      refine lt_of_lt_of_le ?_ (le_const _ hz)
      rw [(pieces a b (-s) ha hab hb hz).1 (by linarith), h2g, neg_sq, show a - -s = s + a by ring,
        show 2 * ((1 - s ^ 2) * (s + a) / (2 * g * (1 - b ^ 2))) = (1 - s ^ 2) * (s + a) / (g * (1 - b ^ 2)) by field_simp [hg.ne', hbd.ne'],
        htout, ← hmax]; linarith only [hrat]
    · have hlow : -t < -b := by dsimp [g] at hg_lt; linarith
      have hhigh : g ≤ -a := by dsimp [g]; linarith
      have hz : s ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith, hs.le⟩
      have had : 0 < 1 - a ^ 2 := by nlinarith
      have hrat := outer_ratio ht ht' hg hg_lt hts hs hlow hhigh (by linarith)
      rw [neg_sq, show s + -b = s - b by ring] at hrat
      refine lt_of_lt_of_le ?_ (le_const _ hz)
      rw [(pieces a b s ha hab hb hz).2.2 (by linarith), h2g,
        show 2 * ((1 - s ^ 2) * (s - b) / (2 * g * (1 - a ^ 2))) = (1 - s ^ 2) * (s - b) / (g * (1 - a ^ 2)) by field_simp [hg.ne', had.ne'],
        htout, ← hmax]; linarith only [hrat]
  · have hge : t ≤ g := le_of_not_gt hg_lt
    have hstrict : t < g ∨ a + b ≠ 0 := by
      by_cases h' : t < g
      · exact Or.inl h'
      · exact Or.inr fun heq => hne ⟨by dsimp [g] at h' hge; linarith, by dsimp [g] at h' hge; linarith⟩
    let u := 1 - g ^ 2; let d := (1 - a ^ 2) * (1 - b ^ 2); let p := g ^ 2 * (u + 3 * h ^ 2)
    have hh1 : a ≤ h := by dsimp [h]; linarith
    have hh2 : h ≤ b := by dsimp [h]; linarith
    have hh : h ∈ Set.Icc (-1 : ℝ) 1 := ⟨ha.le.trans hh1, hh2.trans hb.le⟩
    have he1 : a = h - g := by dsimp [h, g]; ring
    have he2 : b = h + g := by dsimp [h, g]; ring
    have hAn : 0 < 1 - a ^ 2 := by nlinarith
    have hBn : 0 < 1 - b ^ 2 := by nlinarith
    have hd : 0 < d := mul_pos hAn hBn
    have hv : 0 < u - h ^ 2 := by
      have : (1 - a ^ 2) + (1 - b ^ 2) = 2 * (u - h ^ 2) := by rw [he1, he2]; dsimp [u]; ring
      linarith
    have hu : 0 < u := by linarith [sq_nonneg h]
    have hdb : d ≤ u ^ 2 := by
      have : d = (u - h ^ 2) ^ 2 - 4 * (g ^ 2 * h ^ 2) := by dsimp only [d, u]; rw [he1, he2]; ring
      exact (show d ≤ (u - h ^ 2) ^ 2 by nlinarith [sq_nonneg g, sq_nonneg h]).trans (pow_le_pow_left₀ hv.le (by linarith [sq_nonneg h]) 2)
    have hcross : g ^ 2 * d ≤ (g ^ 2 * u) * u := (mul_le_mul_of_nonneg_left hdb (sq_nonneg g)).trans_eq (by ring)
    have hcmp : t ^ 2 / (1 - t ^ 2) < p / d := by
      rcases hstrict with hgt | hsh
      · have hrat : g ^ 2 / u ≤ p / d := (div_le_div_iff₀ hu hd).2 (hcross.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (show u ≤ u + 3 * h ^ 2 by linarith [sq_nonneg h]) (sq_nonneg g)) hu.le))
        exact ((div_lt_div_iff₀ htden hu).2 (by dsimp [u]; nlinarith [pow_lt_pow_left₀ hgt ht.le (by decide : (2 : ℕ) ≠ 0)])).trans_le hrat
      · have hsh' : h ≠ 0 := by dsimp [h]; exact div_ne_zero hsh (by norm_num)
        have hrat' : g ^ 2 / u < p / d := (div_lt_div_iff₀ hu hd).2 (hcross.trans_lt (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left (by linarith [sq_pos_of_ne_zero hsh']) (by positivity)) hu))
        exact ((div_le_div_iff₀ htden hu).2 (by dsimp [u]; nlinarith [pow_le_pow_left₀ ht.le hge 2])).trans_lt hrat'
    have hmid : lebesgueFunction ![(-1 : ℝ), a, b, 1] h = 1 + 2 * (p / d) := by
      rw [(pieces a b h ha hab hb hh).2.1 hh1 hh2]; dsimp only [p, d, u]
      rw [show (h - a) * (b - h) * (1 + a * b + (a + b) * h) = g ^ 2 * (1 - g ^ 2 + 3 * h ^ 2) by rw [he1, he2]; ring]
    refine lt_of_lt_of_le ?_ (le_const _ hh)
    rw [hmid, show (1 + t ^ 2) / (1 - t ^ 2) = 1 + 2 * (t ^ 2 / (1 - t ^ 2)) by field_simp [htden.ne']; ring]; linarith only [hcmp]

end Erdos1129S

theorem OMA.solution : type_of% @Erdos1129.erdos_1129.variants.four_nodes := by
  open Erdos1129 Erdos1129S in
  intro t ht hroot
  have ht' : t < 1 / 2 := by
    by_contra! h
    have : (1 / 2 : ℝ) ^ 4 ≤ t ^ 4 := by gcongr
    nlinarith only [hroot, this, sq_nonneg t, pow_nonneg ht.le 6]
  have htden : 0 < 1 - t ^ 2 := by nlinarith
  let s := t * (4 + 9 * t ^ 2) / (3 + t ^ 2)
  have hden : 0 < 3 + t ^ 2 := by positivity
  have hlin : (3 + t ^ 2) * s = t * (4 + 9 * t ^ 2) := by dsimp [s]; field_simp
  have hcrit : 3 * s ^ 2 - 2 * t * s - 1 = 0 := by
    have h : (3 * s ^ 2 - 2 * t * s - 1) * (3 + t ^ 2) ^ 2 = 9 * (25 * t ^ 6 + 17 * t ^ 4 + 2 * t ^ 2 - 1) := by dsimp [s]; field_simp; ring
    rw [hroot, mul_zero] at h; exact (mul_eq_zero.1 h).resolve_right (pow_ne_zero _ hden.ne')
  have hts : t < s := (lt_div_iff₀ hden).2 (by nlinarith [mul_pos ht (show 0 < 1 + 8 * t ^ 2 by positivity)])
  have hsmax : prof t s = 2 * t ^ 3 := by
    calc prof t s = 2 / 9 * ((3 + t ^ 2) * s - 4 * t) - (3 * s ^ 2 - 2 * t * s - 1) * (3 * s - t) / 9 := by unfold prof; ring
      _ = _ := by rw [hcrit, hlin]; ring
  have hs1 : s < 1 := by
    have hp : 0 < (1 - s ^ 2) * (s - t) := by change 0 < prof t s; rw [hsmax]; positivity
    have : 0 < 1 - s ^ 2 := by by_contra! hno; exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg hno (by linarith))) hp
    nlinarith [sq_nonneg (s - 1)]
  have hup (z : ℝ) (hz : z ≥ t) : prof t z ≤ 2 * t ^ 3 := by
    rw [← hsmax]
    have heq : prof t s - prof t z = (z - s) ^ 2 * (z + 2 * s - t) + (z - s) * (3 * s ^ 2 - 2 * t * s - 1) := by unfold prof; ring
    rw [hcrit, mul_zero, add_zero] at heq; linarith [mul_nonneg (sq_nonneg (z - s)) (show 0 ≤ z + 2 * s - t by linarith)]
  have hVal : lebesgueConstant (![(-1 : ℝ), -t, t, 1] : Fin 4 → ℝ) = (1 + t ^ 2) / (1 - t ^ 2) := by
    have hmid z (hz : z ∈ Set.Icc (-1 : ℝ) 1) (ha : -t ≤ z) (hb : z ≤ t) :
        lebesgueFunction ![(-1 : ℝ), -t, t, 1] z = 1 + 2 * ((t ^ 2 - z ^ 2) / (1 - t ^ 2)) := by
      rw [(pieces (-t) t z (by linarith) (by linarith) (by linarith) hz).2.1 ha hb, neg_sq]; field_simp [htden.ne']; ring
    have htin : (1 + t ^ 2) / (1 - t ^ 2) = 1 + 2 * (t ^ 2 / (1 - t ^ 2)) := by field_simp [htden.ne']; ring
    have htout : (1 + t ^ 2) / (1 - t ^ 2) = 1 + (2 * t ^ 3) / (t * (1 - t ^ 2)) := by field_simp [ht.ne', htden.ne']; ring
    apply le_antisymm
    · refine csSup_le ⟨_, 0, by norm_num, rfl⟩ ?_
      rintro _ ⟨z, hz, rfl⟩
      obtain ⟨hl, _, hr⟩ := pieces (-t) t z (by linarith) (by linarith) (by linarith) hz
      by_cases ha : z < -t
      · rw [hl ha.le, show t - -t = 2 * t by ring, show (1 - z ^ 2) * (-t - z) = prof t (-z) by unfold prof; ring,
          show 2 * (prof t (-z) / (2 * t * (1 - t ^ 2))) = prof t (-z) / (t * (1 - t ^ 2)) by field_simp [ht.ne', htden.ne'], htout]
        linarith only [div_le_div_of_nonneg_right (hup (-z) (by linarith)) (mul_nonneg ht.le htden.le)]
      · by_cases hb : t < z
        · rw [hr hb.le, neg_sq, show t - -t = 2 * t by ring,
            show 2 * ((1 - z ^ 2) * (z - t) / (2 * t * (1 - t ^ 2))) = prof t z / (t * (1 - t ^ 2)) by unfold prof; field_simp [ht.ne', htden.ne'], htout]
          linarith only [div_le_div_of_nonneg_right (hup z hb.le) (mul_nonneg ht.le htden.le)]
        · rw [hmid z hz (le_of_not_gt ha) (le_of_not_gt hb), htin]
          linarith [div_le_div_of_nonneg_right (show t ^ 2 - z ^ 2 ≤ t ^ 2 by linarith [sq_nonneg z]) htden.le]
    · rw [← show lebesgueFunction ![(-1 : ℝ), -t, t, 1] 0 = (1 + t ^ 2) / (1 - t ^ 2) by rw [hmid 0 (by norm_num) (by linarith) ht.le, htin]; simp]
      exact le_const _ (by norm_num)
  have hcan : IsCanonical (![(-1 : ℝ), -t, t, 1] : Fin 4 → ℝ) :=
    ⟨⟨strict4 (by linarith) (by linarith) (by linarith), fun i => by fin_cases i <;> norm_num [Set.mem_Icc] <;> constructor <;> linarith⟩, ⟨0, rfl⟩, ⟨3, rfl⟩⟩
  refine ⟨?_, hVal⟩; ext x
  change (IsCanonical x ∧ IsMinimiser x) ↔ x ∈ ({![(-1 : ℝ), -t, t, 1]} : Set (Fin 4 → ℝ))
  rw [Set.mem_singleton_iff]; constructor
  · rintro ⟨hx, hmin⟩
    have hA : x 0 = -1 := le_antisymm (by obtain ⟨i, hi⟩ := hx.2.1; exact hi ▸ hx.1.1.monotone (Fin.zero_le i)) (hx.1.2 0).1
    have hD : x 3 = 1 := le_antisymm (hx.1.2 3).2 (by obtain ⟨i, hi⟩ := hx.2.2; exact hi ▸ hx.1.1.monotone (by fin_cases i <;> decide))
    have ha : -1 < x 1 := hA ▸ hx.1.1 (by decide : (0 : Fin 4) < 1)
    have hab : x 1 < x 2 := hx.1.1 (by decide); have hb : x 2 < 1 := hD ▸ hx.1.1 (by decide : (2 : Fin 4) < 3)
    have hx' : x = ![(-1 : ℝ), x 1, x 2, 1] := (coords x).trans (by rw [hA, hD])
    have hc : x 1 = -t ∧ x 2 = t := by
      by_contra hne; have hlt := strict_cmp ha hab hb ht ht' hts hs1 hsmax hne
      have hm := hmin.2 _ hcan.1; rw [hVal, hx'] at hm; exact (not_lt_of_ge hm) hlt
    exact (coords x).trans (by rw [hA, hc.1, hc.2, hD])
  · rintro rfl; refine ⟨hcan, hcan.1, fun y hy => ?_⟩
    let r := (y 3 - y 0) / 2; let c := (y 3 + y 0) / 2; let u i := (y i - c) / r
    have h03 : y 0 < y 3 := hy.1 (by decide); have hr : 0 < r := by dsimp [r]; linarith
    have hu : StrictMono u := fun _ _ hij => (div_lt_div_iff_of_pos_right hr).2 (sub_lt_sub_right (hy.1 hij) _)
    have hu0 : u 0 = -1 := (div_eq_iff hr.ne').2 (by dsimp [c, r]; ring)
    have hu3 : u 3 = 1 := (div_eq_iff hr.ne').2 (by dsimp [c, r]; ring)
    have hback : (fun i => r * u i + c) = y := funext fun i => by dsimp [u]; field_simp; ring
    have hle : lebesgueConstant (![(-1 : ℝ), u 1, u 2, 1] : Fin 4 → ℝ) ≤ lebesgueConstant y := by
      have htu : u = ![(-1 : ℝ), u 1, u 2, 1] := (coords u).trans (by rw [hu0, hu3])
      rw [← htu]
      refine csSup_le ⟨_, 0, by norm_num, rfl⟩ ?_
      rintro _ ⟨z, hz, rfl⟩
      have haff : lebesgueFunction y (r * z + c) = lebesgueFunction u z := by
        rw [← hback]; simp only [lebesgueFunction_eq]
        simp_rw [show ∀ a b : ℝ, r * a + c - (r * b + c) = r * (a - b) by intros; ring, mul_div_mul_left _ _ hr.ne']
      rw [← haff]
      have hL : y 0 ≤ r * z + c := by rw [← show r * (-1 : ℝ) + c = y 0 by dsimp [r, c]; ring]; exact add_le_add_left (mul_le_mul_of_nonneg_left hz.1 hr.le) c
      have hR : r * z + c ≤ y 3 := by rw [← show r * (1 : ℝ) + c = y 3 by dsimp [r, c]; ring]; exact add_le_add_left (mul_le_mul_of_nonneg_left hz.2 hr.le) c
      exact le_const y ⟨(hy.2 0).1.trans hL, hR.trans (hy.2 3).2⟩
    refine le_trans ?_ hle
    by_cases h : u 1 = -t ∧ u 2 = t
    · rw [h.1, h.2]
    · rw [hVal]; exact (strict_cmp (hu0 ▸ hu (by decide : (0 : Fin 4) < 1)) (hu (by decide)) (hu3 ▸ hu (by decide : (2 : Fin 4) < 3)) ht ht' hts hs1 hsmax h).le
