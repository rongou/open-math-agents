import OMAStatements.S_mo_308960
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions

namespace OMA.Mo308960Proof

noncomputable section

open OMA.S_mo_308960
open MvPolynomial

private abbrev MP (k : ℕ) := MvPolynomial (Fin k) ℚ
private abbrev Ex (k : ℕ) := Fin k →₀ ℕ

private def wt {k : ℕ} (w : Fin k → ℕ) (m : Ex k) : ℕ :=
  ∑ i, w i * m i

private lemma wt_add {k : ℕ} (w : Fin k → ℕ) (a b : Ex k) :
    wt w (a + b) = wt w a + wt w b := by
  simp [wt, Finsupp.add_apply, mul_add, Finset.sum_add_distrib]

private lemma coeff_filter {k : ℕ} (w : Fin k → ℕ) (d : ℕ) (p : MP k) (m : Ex k) :
    coeff m (weightGrading w d p) = if wt w m = d then coeff m p else 0 := by
  classical
  simp only [weightGrading, coeff_sum]
  have h (u : Ex k) :
      coeff m (if wt w u = d then monomial u (coeff u p) else 0) =
        if u = m then (if wt w m = d then coeff m p else 0) else 0 := by
    by_cases hu : u = m
    · subst u
      split <;> simp
    · by_cases hw : wt w u = d <;> simp [hw, hu, coeff_monomial]
  change (∑ u ∈ p.support, coeff m (if wt w u = d then monomial u (coeff u p) else 0)) = _
  rw [Finset.sum_congr rfl (fun u _ => h u), Finset.sum_ite_eq']
  split_ifs with hm <;> simp_all

private lemma homog_iff {k : ℕ} {w : Fin k → ℕ} {d : ℕ} {p : MP k} :
    isHomog (weightGrading w) d p ↔ ∀ m ∈ p.support, wt w m = d := by
  constructor
  · intro h m hm
    have hc := congrArg (coeff m) h
    rw [coeff_filter] at hc
    exact by_contra fun hn => (mem_support_iff.mp hm) (by simpa [hn] using hc.symm)
  · intro h
    apply MvPolynomial.ext
    intro m
    rw [coeff_filter]
    by_cases hm : m ∈ p.support
    · simp [h m hm]
    · simp [notMem_support_iff.mp hm]

private lemma weight_ok {k : ℕ} (w : Fin k → ℕ) : isNatGrading (weightGrading w) := by
  classical
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro d p q
    apply MvPolynomial.ext
    intro m
    simp only [coeff_add, coeff_filter]
    split_ifs <;> simp
  · intro d e p
    apply MvPolynomial.ext
    intro m
    simp only [coeff_filter]
    split_ifs <;> simp_all [coeff_filter]
  · intro p
    let N := p.support.sup (wt w) + 1
    have hh (m : Ex k) (hm : m ∈ p.support) : wt w m < N :=
      Nat.lt_succ_of_le (Finset.le_sup hm)
    refine ⟨N, ?_, ?_⟩
    · intro d hd
      apply MvPolynomial.ext
      intro m
      by_cases hm : m ∈ p.support
      · have : wt w m ≠ d := by have := hh m hm; omega
        simp [coeff_filter, this]
      · simp [coeff_filter, notMem_support_iff.mp hm]
    · apply MvPolynomial.ext
      intro m
      rw [coeff_sum]
      by_cases hm : m ∈ p.support
      · simp only [coeff_filter]
        rw [Finset.sum_ite_eq]
        simp [Finset.mem_range.mpr (hh m hm)]
      · simp [coeff_filter, notMem_support_iff.mp hm]
  · apply homog_iff.mpr
    intro m hm
    have h : m = 0 := by simpa [coeff_one, Ne.symm] using hm
    subst m
    simp [wt]
  · intro d i j p q
    have h : isHomog (weightGrading w) (i + j)
        (weightGrading w i p * weightGrading w j q) := by
      apply homog_iff.mpr
      intro m hm
      rw [mem_support_iff, coeff_mul] at hm
      obtain ⟨x, hx, hn⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
      rw [coeff_filter, coeff_filter] at hn
      split_ifs at hn with h1 h2
      · rw [← Finset.mem_antidiagonal.mp hx, wt_add, h1, h2]
      all_goals simp_all
    apply MvPolynomial.ext
    intro m
    by_cases hd : d = i + j
    · subst d
      rw [if_pos rfl]
      exact congrArg (coeff m) h
    · rw [if_neg hd, coeff_filter]
      by_cases hc : coeff m (weightGrading w i p * weightGrading w j q) = 0
      · simp [hc]
      · rw [if_neg (fun he => hd (he.symm.trans (homog_iff.mp h m (mem_support_iff.mpr hc)))), coeff_zero]

private lemma scale_at {A : Type} [Zero A] (g : ℕ → A → A)
    {m : ℕ} (hm : 0 < m) (d : ℕ) (a : A) :
    scaleGrading m g (m * d) a = g d a := by
  simp [scaleGrading, Nat.mul_div_right _ hm]

private lemma scale_off {A : Type} [Zero A] (g : ℕ → A → A)
    {m d : ℕ} (h : ¬ m ∣ d) (a : A) : scaleGrading m g d a = 0 := by
  simp [scaleGrading, ← Nat.dvd_iff_mod_eq_zero, h]

private lemma scale_sum {A : Type} [CommRing A] (g : ℕ → A → A)
    {m : ℕ} (hm : 0 < m) (a : A) (N : ℕ) :
    (∑ d ∈ Finset.range (m * N), scaleGrading m g d a) =
      ∑ d ∈ Finset.range N, g d a := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih, Finset.sum_range_succ]
    congr 1
    calc
      _ = ∑ k ∈ Finset.range m, if k = 0 then g N a else 0 := by
        apply Finset.sum_congr rfl
        intro k hk
        by_cases h : k = 0
        · subst k
          simpa using scale_at g hm N a
        · have hb := Finset.mem_range.mp hk
          have hmod : (m * N + k) % m = k := by
            rw [Nat.add_mod, Nat.mul_mod_right, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hb]
          simp [scaleGrading, hmod, h]
      _ = _ := by simp [hm]

private lemma scale_ok {A : Type} [CommRing A] {g : ℕ → A → A}
    (hg : isNatGrading g) {m : ℕ} (hm : 0 < m) : isNatGrading (scaleGrading m g) := by
  obtain ⟨hadd, hproj, hsum, hone, hmul⟩ := hg
  have hz (d : ℕ) : g d 0 = 0 := by
    have h := hadd d 0 0
    rw [add_zero] at h
    exact add_left_cancel (a := g d 0) (by simpa only [add_zero] using h : g d 0 + 0 = g d 0 + g d 0) |>.symm
  have hsz (d : ℕ) : scaleGrading m g d 0 = 0 := by simp [scaleGrading, hz]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro d a b
    by_cases hd : d % m = 0 <;> simp [scaleGrading, hd, hadd]
  · intro d e a
    by_cases hd : m ∣ d <;> by_cases he : m ∣ e
    · obtain ⟨d, rfl⟩ := hd
      obtain ⟨e, rfl⟩ := he
      simp [scale_at, hm, hproj, Nat.mul_right_inj hm.ne']
    · have h : d ≠ e := fun h => he (h ▸ hd)
      simp [scale_off, he, h, hsz]
    · simp [scale_off, hd]
    · simp [scale_off, hd]
  · intro a
    obtain ⟨N, hb, hs⟩ := hsum a
    refine ⟨m * N, ?_, (scale_sum g hm a N).trans hs⟩
    intro d hd
    by_cases hh : m ∣ d
    · obtain ⟨q, rfl⟩ := hh
      rw [scale_at g hm]
      exact hb q (Nat.le_of_mul_le_mul_left hd hm)
    · exact scale_off g hh a
  · simpa [scaleGrading] using hone
  · intro d i j a b
    by_cases hi : m ∣ i <;> by_cases hj : m ∣ j
    · obtain ⟨i, rfl⟩ := hi
      obtain ⟨j, rfl⟩ := hj
      rw [scale_at g hm, scale_at g hm, ← mul_add]
      by_cases hd : m ∣ d
      · obtain ⟨d, rfl⟩ := hd
        rw [scale_at g hm, hmul]
        simp [Nat.mul_right_inj hm.ne']
      · have hh : d ≠ m * (i + j) := by
          intro h
          exact hd (h ▸ dvd_mul_right m (i + j))
        rw [scale_off g hd, if_neg hh]
    all_goals simp [scale_off, hi, hj, hsz]

private lemma scale_comp {A : Type} [Zero A] (g : ℕ → A → A)
    {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    scaleGrading m (scaleGrading n g) = scaleGrading (m * n) g := by
  funext d a
  by_cases hd : m ∣ d
  · obtain ⟨q, rfl⟩ := hd
    rw [scale_at _ hm]
    by_cases hq : n ∣ q
    · obtain ⟨j, rfl⟩ := hq
      rw [← mul_assoc, scale_at _ (Nat.mul_pos hm hn), scale_at _ hn]
    · have h : ¬ m * n ∣ m * q := by
        rintro ⟨j, hj⟩
        exact hq ⟨j, (Nat.mul_right_inj hm.ne').mp (by rwa [mul_assoc] at hj)⟩
      rw [scale_off _ hq, scale_off _ h]
  · rw [scale_off _ hd, scale_off _ (fun h => hd (dvd_trans (dvd_mul_right m n) h))]

private lemma scale_point {A : Type} [CommRing A] (g : ℕ → A → A)
    {m : ℕ} (hm : 0 < m) (P : A → Prop) :
    isProjPoint (scaleGrading m g) P ↔ isProjPoint g P := by
  constructor <;> rintro ⟨h0, ha, hp, h1, hpr, hh, ⟨x, hx, hnx⟩⟩
  · exact ⟨h0, ha, hp, h1, hpr, fun a h d => by
      simpa [scale_at, hm] using hh a h (m * d),
      ⟨x, by simpa [isIrrelevant, scaleGrading] using hx, hnx⟩⟩
  · refine ⟨h0, ha, hp, h1, hpr, ?_, ⟨x, by simpa [isIrrelevant, scaleGrading] using hx, hnx⟩⟩
    intro a h d
    by_cases hd : m ∣ d
    · obtain ⟨d, rfl⟩ := hd
      simpa [scale_at, hm] using hh a h d
    · simpa [scale_off g hd] using h0

private noncomputable def ex2 (i j : ℕ) : Ex 2 := Finsupp.single 0 i + Finsupp.single 1 j
private noncomputable def ex3 (i j k : ℕ) : Ex 3 := Finsupp.single 0 i + Finsupp.single 1 j + Finsupp.single 2 k

@[simp] private lemma ex2_zero (i j : ℕ) : ex2 i j 0 = i := by simp [ex2]
@[simp] private lemma ex2_one (i j : ℕ) : ex2 i j 1 = j := by simp [ex2]
@[simp] private lemma ex3_zero (i j k : ℕ) : ex3 i j k 0 = i := by simp [ex3]
@[simp] private lemma ex3_one (i j k : ℕ) : ex3 i j k 1 = j := by simp [ex3]
@[simp] private lemma ex3_two (i j k : ℕ) : ex3 i j k 2 = k := by simp [ex3]

private lemma ex2_eta (m : Ex 2) : ex2 (m 0) (m 1) = m := by
  ext i
  fin_cases i <;> simp

private def w2 (a b : ℕ) (i : Fin 2) := if i = 0 then a else b
private def w3 (n : ℕ) (i : Fin 3) := if i = 2 then n else 1

private lemma wt2 (a b : ℕ) (m : Ex 2) : wt (w2 a b) m = a * m 0 + b * m 1 := by
  simp [wt, w2, Fin.sum_univ_two]

private lemma wt3 (n : ℕ) (m : Ex 3) : wt (w3 n) m = m 0 + m 1 + n * m 2 := by
  simp [wt, w3, Fin.sum_univ_three, add_assoc]

private lemma supp_mono {k : ℕ} {u m : Ex k} {c : ℚ}
    (hm : m ∈ (monomial u c).support) : u = m := by
  rw [mem_support_iff, coeff_monomial] at hm
  split_ifs at hm with h
  · exact h
  · exact (hm rfl).elim

private lemma sum_homog {ι : Type*} {k d : ℕ} (w : Fin k → ℕ) (s : Finset ι)
    (e : ι → Ex k) (c : ι → ℚ) (h : ∀ i ∈ s, wt w (e i) = d) :
    isHomog (weightGrading w) d (∑ i ∈ s, monomial (e i) (c i)) := by
  classical
  apply homog_iff.mpr
  intro m hm
  rw [mem_support_iff, coeff_sum] at hm
  obtain ⟨i, hi, hn⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
  rw [← supp_mono (mem_support_iff.mpr hn)]
  exact h i hi

private lemma ev2_mono (m : Ex 2) (c : ℚ) :
    eval2AtX1 (monomial m c) = Polynomial.monomial (m 1) c := by
  rw [eval2AtX1, coe_eval₂Hom, eval₂_monomial,
    Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _)]
  simp [Fin.prod_univ_two, Polynomial.C_mul_X_pow_eq_monomial]

private lemma evX_mono (m : Ex 3) (c : ℚ) :
    eval3AtX1 (monomial m c) = monomial (ex2 (m 1) (m 2)) c := by
  rw [eval3AtX1, coe_eval₂Hom, eval₂_monomial,
    Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _)]
  simp [Fin.prod_univ_three, X_pow_eq_monomial, ex2, monomial_mul, C_mul_monomial]

private lemma evZ_mono (m : Ex 3) (c : ℚ) :
    eval3AtZ1 (monomial m c) = monomial (ex2 (m 0) (m 1)) c := by
  rw [eval3AtZ1, coe_eval₂Hom, eval₂_monomial,
    Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _)]
  simp [Fin.prod_univ_three, X_pow_eq_monomial, ex2, monomial_mul, C_mul_monomial]

private lemma proj_zero (P : MP 2 → Prop) :
    ¬ isProjPoint (weightGrading (fun _ : Fin 2 => 0)) P := by
  rintro ⟨h0, _, _, _, _, _, f, hf, hnf⟩
  have he : isHomog (weightGrading (fun _ : Fin 2 => 0)) 0 f :=
    homog_iff.mpr (by simp [wt])
  have : f = 0 := he.symm.trans hf
  exact hnf (this ▸ h0)

private lemma proj_cover (a b : ℕ) (P : MP 2 → Prop)
    (hp : isProjPoint (weightGrading (w2 a b)) P) (h0 : P (X 0))
    (h1 : b ≠ 0 → P (X 1)) : False := by
  obtain ⟨hz, ha, hmul, _, _, _, f, hf, hnf⟩ := hp
  apply hnf
  conv => arg 1; rw [f.as_sum]
  refine Finset.sum_induction _ P ha hz ?_
  intro m hm
  have hdeg : wt (w2 a b) m ≠ 0 := by
    intro hd
    have hc := congrArg (coeff m) hf
    rw [coeff_filter, if_pos hd, coeff_zero] at hc
    exact (mem_support_iff.mp hm) hc
  rw [wt2] at hdeg
  have fac (i : Fin 2) (hi : 0 < m i) (hx : P (X i)) :
      P (monomial m (coeff m f)) := by
    nth_rw 1 [← Finsupp.erase_add_single i m]
    rw [monomial_add_single, ← Nat.sub_add_cancel hi, pow_succ]
    rw [← mul_assoc]
    exact hmul _ _ hx
  by_cases hm0 : m 0 = 0
  · have hb : b ≠ 0 := by intro h; simp [h, hm0] at hdeg
    have hm1 : 0 < m 1 := by
      by_contra! h
      simp [hm0, Nat.eq_zero_of_le_zero h] at hdeg
    exact fac 1 hm1 (h1 hb)
  · exact fac 0 (Nat.pos_of_ne_zero hm0) h0

private lemma chart2_bridge (a b : ℕ) (p : Polynomial ℚ) :
    p ∈ chart2X a b ↔
      ∃ (k : ℕ) (f : MP 2), isHomog (weightGrading (w2 a b)) (k * a) f ∧ eval2AtX1 f = p := by
  constructor
  · intro hp
    let q (j : ℕ) := (b * j) / a
    let k := p.support.sup q
    let e (j : ℕ) := ex2 (k - q j) j
    refine ⟨k, ∑ j ∈ p.support, monomial (e j) (p.coeff j), ?_, ?_⟩
    · apply sum_homog
      intro j hj
      have hq : q j ≤ k := Finset.le_sup hj
      have hq' : a * q j = b * j := Nat.mul_div_cancel' (hp j hj)
      simp only [wt2, e, ex2_zero, ex2_one]
      rw [← hq', ← mul_add, Nat.sub_add_cancel hq, mul_comm]
    · simp only [map_sum, ev2_mono, e, ex2_one]
      exact p.as_sum_support.symm
  · rintro ⟨k, f, hf, rfl⟩
    rw [f.as_sum, map_sum]
    apply sum_mem
    intro m hm
    rw [ev2_mono]
    intro j hj
    have hj' := Finset.mem_singleton.mp (Polynomial.support_monomial_subset _ _ hj)
    subst j
    have hd := homog_iff.mp hf m hm
    rw [wt2, mul_comm k a] at hd
    exact (Nat.dvd_add_iff_right (dvd_mul_right a (m 0))).mpr (hd ▸ dvd_mul_right a k)

private lemma chartX_lift (n : ℕ) (p : MP 2) :
    ∃ (k : ℕ) (f : MP 3), isHomog (weightGrading (w3 n)) k f ∧ eval3AtX1 f = p := by
  let q (m : Ex 2) := m 0 + n * m 1
  let k := p.support.sup q
  let e (m : Ex 2) := ex3 (k - q m) (m 0) (m 1)
  refine ⟨k, ∑ m ∈ p.support, monomial (e m) (coeff m p), ?_, ?_⟩
  · apply sum_homog
    intro m hm
    have hq : q m ≤ k := Finset.le_sup hm
    simp only [wt3, e, ex3_zero, ex3_one, ex3_two]
    change k - q m + m 0 + n * m 1 = k
    rw [add_assoc, ← show q m = m 0 + n * m 1 from rfl, Nat.sub_add_cancel hq]
  · simpa only [map_sum, evX_mono, e, ex3_one, ex3_two, ex2_eta] using p.as_sum.symm

private lemma chartZ_bridge (n : ℕ) (p : MP 2) :
    p ∈ veroneseChart n ↔
      ∃ (k : ℕ) (f : MP 3), isHomog (weightGrading (w3 n)) (k * n) f ∧ eval3AtZ1 f = p := by
  constructor
  · intro hp
    let q (m : Ex 2) := (m 0 + m 1) / n
    let k := p.support.sup q
    let e (m : Ex 2) := ex3 (m 0) (m 1) (k - q m)
    refine ⟨k, ∑ m ∈ p.support, monomial (e m) (coeff m p), ?_, ?_⟩
    · apply sum_homog
      intro m hm
      have hq : q m ≤ k := Finset.le_sup hm
      have hq' : n * q m = m 0 + m 1 := Nat.mul_div_cancel' (hp m hm)
      simp only [wt3, e, ex3_zero, ex3_one, ex3_two]
      rw [← hq', ← mul_add, Nat.add_sub_of_le hq, mul_comm]
    · simpa only [map_sum, evZ_mono, e, ex3_zero, ex3_one, ex2_eta] using p.as_sum.symm
  · rintro ⟨k, f, hf, rfl⟩
    rw [f.as_sum, map_sum]
    apply sum_mem
    intro m hm
    rw [evZ_mono]
    intro j hj
    rw [← supp_mono hj, ex2_zero, ex2_one]
    have hd := homog_iff.mp hf m hm
    rw [wt3] at hd
    exact (Nat.dvd_add_iff_left (dvd_mul_right n (m 2))).mpr (hd ▸ dvd_mul_left n k)

private lemma chart2_equiv (a b : ℕ) (ha : 0 < a) :
    Nonempty (chart2X a b ≃+* Polynomial ℚ) := by
  classical
  let g := a.gcd b
  let r := a / g
  let s := b / g
  have hg : 0 < g := Nat.gcd_pos_of_pos_left b ha
  have har : g * r = a := Nat.mul_div_cancel' (Nat.gcd_dvd_left a b)
  have hbs : g * s = b := Nat.mul_div_cancel' (Nat.gcd_dvd_right a b)
  have hr : 0 < r := by
    by_contra! h
    simp [Nat.eq_zero_of_le_zero h] at har
    omega
  have hcop : r.Coprime s := Nat.coprime_div_gcd_div_gcd hg
  have hd (j : ℕ) : a ∣ b * j ↔ r ∣ j := by
    rw [← har, ← hbs, mul_assoc, mul_dvd_mul_iff_left hg.ne']
    exact ⟨hcop.dvd_of_dvd_mul_left, fun h => dvd_mul_of_dvd_right h s⟩
  let F : Polynomial ℚ →+* chart2X a b :=
    (Polynomial.expand ℚ r).toRingHom.codRestrict _ (fun p j hj => by
      change j ∈ (Polynomial.expand ℚ r p).support at hj
      rw [Polynomial.mem_support_iff, Polynomial.coeff_expand hr] at hj
      by_cases h : r ∣ j
      · exact (hd j).mpr h
      · simp [h] at hj)
  refine ⟨(RingEquiv.ofBijective F ⟨?_, ?_⟩).symm⟩
  · intro p q hpq
    ext i
    have h := congrArg (fun z : chart2X a b => z.1.coeff (r * i)) hpq
    simpa [F, Polynomial.coeff_expand_mul' hr] using h
  · intro p
    refine ⟨∑ j ∈ p.1.support, Polynomial.monomial (j / r) (p.1.coeff j), ?_⟩
    apply Subtype.ext
    change Polynomial.expand ℚ r _ = _
    rw [map_sum]
    conv_rhs => rw [p.1.as_sum_support]
    apply Finset.sum_congr rfl
    intro j hj
    rw [Polynomial.expand_monomial, mul_comm, Nat.mul_div_cancel' ((hd j).mp (p.2 j hj))]

private def deg (m : Ex 2) := m 0 + m 1

@[simp] private lemma deg_zero : deg 0 = 0 := by simp [deg]

private lemma deg_add (m u : Ex 2) : deg (m + u) = deg m + deg u := by
  simp [deg, Finsupp.add_apply]
  omega

@[simp] private lemma deg_ex2 (i j : ℕ) : deg (ex2 i j) = i + j := by simp [deg]

private noncomputable def vm (n : ℕ) (m : Ex 2) (c : ℚ) (h : n ∣ deg m) :
    veroneseChart n :=
  ⟨monomial m c, fun _ hj => supp_mono hj ▸ h⟩

private lemma vm_vertex {n : ℕ} {m : Ex 2} (c : ℚ) (h : n ∣ deg m) (hm : 0 < deg m) :
    vertexIdeal n (vm n m c h) := by
  have hn : m ≠ 0 := by
    intro he
    simp [he] at hm
  simp [vertexIdeal, vm, constantCoeff_eq, coeff_monomial, hn]

private noncomputable def constants (n : ℕ) : ℚ →+* veroneseChart n where
  toFun c := ⟨C c, by
    intro m hm
    rw [mem_support_iff, coeff_C] at hm
    split_ifs at hm with h
    · subst m
      simp
    · exact (hm rfl).elim⟩
  map_zero' := Subtype.ext (map_zero C)
  map_one' := Subtype.ext (map_one C)
  map_add' a b := Subtype.ext (map_add C a b)
  map_mul' a b := Subtype.ext (map_mul C a b)

private noncomputable def ix (n : ℕ) (i : Fin (n + 1)) : Ex 2 := ex2 i (n - i)

private lemma ix_deg (n : ℕ) (i : Fin (n + 1)) : deg (ix n i) = n := by
  simp [ix, Nat.add_sub_of_le (Nat.le_of_lt_succ i.isLt)]

private lemma ix_inj (n : ℕ) : Function.Injective (ix n) := by
  intro i j h
  apply Fin.ext
  simpa [ix] using congrArg (fun m : Ex 2 => m 0) h

private noncomputable def cot (n : ℕ) : veroneseChart n →+ (Fin (n + 1) → ℚ) where
  toFun p i := coeff (ix n i) p.1
  map_zero' := by ext i; simp
  map_add' p q := by ext i; simp [coeff_add]

private lemma cot_mul (n : ℕ) (c : ℚ) (p : veroneseChart n) :
    cot n (constants n c * p) = c • cot n p := by
  ext i
  exact coeff_C_mul _ _ _

private lemma cot_surj {n : ℕ} (hn : 0 < n) (v : Fin (n + 1) → ℚ) :
    ∃ p : veroneseChart n, vertexIdeal n p ∧ cot n p = v := by
  classical
  let f (i : Fin (n + 1)) := vm n (ix n i) (v i) (by simp [ix_deg])
  refine ⟨∑ i, f i, ?_, ?_⟩
  · change constantCoeff ((veroneseChart n).subtype (∑ i, f i)) = 0
    rw [map_sum, map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    change vertexIdeal n (f i)
    exact vm_vertex _ _ (by simpa [ix_deg] using hn)
  · ext i
    change coeff (ix n i) ((veroneseChart n).subtype (∑ j, f j)) = v i
    simp only [map_sum, coeff_sum, f, vm, Subring.subtype_apply, coeff_monomial]
    simp [ix_inj n |>.eq_iff]

private lemma vertex_deg {n : ℕ} {p : veroneseChart n}
    (hp : vertexIdeal n p) {m : Ex 2} (hm : m ∈ p.1.support) : n ≤ deg m := by
  have hpos : 0 < deg m := by
    by_contra! hz
    have hm0 : m = 0 := by
      have h : m 0 = 0 ∧ m 1 = 0 := by unfold deg at hz; omega
      rw [← ex2_eta m, h.1, h.2]
      simp [ex2]
    subst m
    exact (mem_support_iff.mp hm) hp
  exact Nat.le_of_dvd hpos (p.2 m hm)

private lemma vertex_sum_prod {n : ℕ} {ι : Type*} (s : Finset ι)
    (a b : ↑s → veroneseChart n)
    (hab : ∀ i, vertexIdeal n (a i) ∧ vertexIdeal n (b i)) :
    inVertexIdealSq n (∑ i, a i * b i) := by
  classical
  let e : ↑s ≃ Fin s.card := Fintype.equivFinOfCardEq (Fintype.card_coe s)
  let A (i : ℕ) := if hi : i < s.card then a (e.symm ⟨i, hi⟩) else 0
  let B (i : ℕ) := if hi : i < s.card then b (e.symm ⟨i, hi⟩) else 0
  refine ⟨Finset.range s.card, A, B, ?_, ?_⟩
  · intro i hi
    have hh := Finset.mem_range.mp hi
    simpa [A, B, hh] using hab (e.symm ⟨i, hh⟩)
  · rw [← Fin.sum_univ_eq_sum_range]
    simpa [A, B] using (e.symm.sum_comp (fun i => a i * b i)).symm

private lemma cot_kernel {n : ℕ} (hn : 0 < n) (p : veroneseChart n) (hp : vertexIdeal n p) :
    cot n p = 0 ↔ inVertexIdealSq n p := by
  classical
  constructor
  · intro hc
    let s := p.1.support
    have hb (m : ↑s) : n + n ≤ deg m.1 := by
      have hge := vertex_deg hp m.2
      have hne : deg m.1 ≠ n := by
        intro he
        let i : Fin (n + 1) := ⟨m.1 0, by unfold deg at he; omega⟩
        have hx : ix n i = m.1 := by
          have hh : n - m.1 0 = m.1 1 := by unfold deg at he; omega
          simp only [ix, i, hh, ex2_eta]
        exact (mem_support_iff.mp m.2) (by simpa [cot, hx] using congrFun hc i)
      obtain ⟨k, hk⟩ := p.2 m m.2
      change deg m.1 = n * k at hk
      have hk2 : 2 ≤ k := by
        by_contra! hh
        interval_cases k
        · rw [Nat.mul_zero] at hk
          omega
        · exact hne (by simpa using hk)
      rw [hk, ← Nat.mul_two]
      exact Nat.mul_le_mul_left n hk2
    let u (m : ↑s) := ex2 (min (m.1 0) n) (n - min (m.1 0) n)
    let v (m : ↑s) := m.1 - u m
    have hu (m : ↑s) : deg (u m) = n := by simp [u, Nat.add_sub_of_le (min_le_right _ _)]
    have huv (m : ↑s) : u m + v m = m.1 := by
      have hh := hb m
      unfold deg at hh
      ext i
      fin_cases i <;> simp [u, v, Finsupp.add_apply]
      omega
    have hv (m : ↑s) : deg (v m) = deg m.1 - n := by
      have h := congrArg deg (huv m)
      rw [deg_add, hu] at h
      omega
    let a (m : ↑s) := vm n (u m) (coeff m.1 p.1) (by simp [hu])
    let b (m : ↑s) := vm n (v m) 1 (by rw [hv]; exact Nat.dvd_sub (p.2 m m.2) (dvd_refl n))
    have hsum : p = ∑ m, a m * b m := by
      apply Subtype.ext
      change p.1 = (veroneseChart n).subtype (∑ m, a m * b m)
      rw [map_sum]
      simp only [a, b, vm, map_mul, Subring.subtype_apply, monomial_mul, mul_one, huv,
        Finset.univ_eq_attach]
      rw [Finset.sum_attach s (fun m => monomial m (coeff m p.1))]
      exact p.1.as_sum
    rw [hsum]
    apply vertex_sum_prod s a b
    intro m
    exact ⟨vm_vertex _ _ (by simpa [hu] using hn), vm_vertex _ _ (by have := hb m; rw [hv]; omega)⟩
  · rintro ⟨s, a, b, hab, rfl⟩
    ext i
    change coeff (ix n i) ((veroneseChart n).subtype (∑ j ∈ s, a j * b j)) = 0
    rw [map_sum, coeff_sum]
    apply Finset.sum_eq_zero
    intro j hj
    change coeff (ix n i) ((a j).1 * (b j).1) = 0
    rw [coeff_mul]
    apply Finset.sum_eq_zero
    intro x hx
    by_contra hh
    have h1 := vertex_deg (hab j hj).1 (mem_support_iff.mpr (left_ne_zero_of_mul hh))
    have h2 := vertex_deg (hab j hj).2 (mem_support_iff.mpr (right_ne_zero_of_mul hh))
    have he := congrArg deg (Finset.mem_antidiagonal.mp hx)
    rw [deg_add, ix_deg] at he
    omega

private lemma equiv_constants {m n : ℕ} (e : veroneseChart m ≃+* veroneseChart n) (c : ℚ) :
    e (constants m c) = constants n c := by
  have hc : (c.den : ℚ) * c = c.num := by
    rw [mul_comm, Rat.mul_den_eq_num]
  have h := congrArg (constants m) hc
  have h' := congrArg (constants n) hc
  have he := congrArg e h
  simp only [map_mul, map_natCast, map_intCast] at he h'
  have hz : (c.den : veroneseChart n) ≠ 0 := by
    intro hz
    have hh := congrArg (fun p : veroneseChart n => constantCoeff p.1) hz
    simp [c.den_nz] at hh
  exact mul_left_cancel₀ hz (he.trans h'.symm)

private lemma dimension_le {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (e : veroneseChart m ≃+* veroneseChart n)
    (he : ∀ p, vertexIdeal n (e p) ↔ vertexIdeal m p) : m ≤ n := by
  classical
  by_contra! hlt
  choose p hp hpc using fun i : Fin (m + 1) => cot_surj hm (Pi.single i (1 : ℚ))
  let T : (Fin (m + 1) → ℚ) →ₗ[ℚ] (Fin (n + 1) → ℚ) :=
    { toFun := fun v => ∑ i, v i • cot n (e (p i))
      map_add' := fun u v => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun c v => by simp [mul_smul, Finset.smul_sum] }
  have hf : Module.finrank ℚ (Fin (n + 1) → ℚ) < Module.finrank ℚ (Fin (m + 1) → ℚ) := by
    simpa using Nat.add_lt_add_right hlt 1
  obtain ⟨v, hv, hv0⟩ :=
    Submodule.exists_mem_ne_zero_of_ne_bot (LinearMap.ker_ne_bot_of_finrank_lt (f := T) hf)
  rw [LinearMap.mem_ker] at hv
  let q := ∑ i, constants m (v i) * p i
  have hq : vertexIdeal m q := by
    change constantCoeff ((veroneseChart m).subtype (∑ i, constants m (v i) * p i)) = 0
    simp only [map_sum, map_mul, Subring.subtype_apply]
    exact Finset.sum_eq_zero fun i _ => mul_eq_zero_of_right _ (hp i)
  have heq : cot n (e q) = 0 := by
    simpa [q, map_sum, map_mul, equiv_constants, cot_mul, T] using hv
  obtain ⟨s, a, b, hab, hs⟩ := (cot_kernel hn (e q) ((he q).mpr hq)).mp heq
  have hsq : inVertexIdealSq m q := by
    refine ⟨s, e.symm ∘ a, e.symm ∘ b, ?_, ?_⟩
    · intro i hi
      exact ⟨(he (e.symm (a i))).mp (by simpa using (hab i hi).1),
        (he (e.symm (b i))).mp (by simpa using (hab i hi).2)⟩
    · simpa only [e.symm_apply_apply, map_sum, map_mul, Function.comp_apply] using congrArg e.symm hs
  have hc : cot m q = v := by
    ext j
    simp [q, map_sum, cot_mul, hpc, Pi.single_apply, Finset.sum_apply]
  exact hv0 (hc.symm.trans ((cot_kernel hm q hq).mpr hsq))

private lemma dimension_eq {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (e : veroneseChart m ≃+* veroneseChart n)
    (he : ∀ p, vertexIdeal n (e p) ↔ vertexIdeal m p) : m = n :=
  Nat.le_antisymm (dimension_le hm hn e he)
    (dimension_le hn hm e.symm (fun p => by simpa using (he (e.symm p)).symm))

private lemma total_as_deg (m : Ex 2) : (m.sum fun _ e => e) = deg m := by
  rw [Finsupp.sum_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => rfl)]
  simp [Fin.sum_univ_two, deg]

private lemma dvd_total {n : ℕ} (p : veroneseChart n) : n ∣ p.1.totalDegree := by
  classical
  by_cases hs : p.1.support.Nonempty
  · obtain ⟨m, hm, he⟩ := Finset.exists_mem_eq_sup _ hs (fun m : Ex 2 => m.sum fun _ e => e)
    change p.1.totalDegree = _ at he
    rw [he, total_as_deg]
    exact p.2 m hm
  · simp [totalDegree, Finset.not_nonempty_iff_eq_empty.mp hs]

private lemma unit_of_degree_zero {n : ℕ} (p : veroneseChart n)
    (hp : p.1 ≠ 0) (hd : p.1.totalDegree = 0) : IsUnit p := by
  let c := coeff 0 p.1
  have hc : p.1 = C c := totalDegree_eq_zero_iff_eq_C.mp hd
  have hc0 : c ≠ 0 := fun h => hp (by simpa [h] using hc)
  have hh : p = constants n c := Subtype.ext hc
  rw [hh]
  exact (isUnit_iff_ne_zero.mpr hc0).map (constants n)

private noncomputable def generator (n i j : ℕ) (h : i + j = n) : veroneseChart n :=
  vm n (ex2 i j) 1 (by simp [h])

private lemma gen_ne {n i j : ℕ} (h : i + j = n) : (generator n i j h).1 ≠ 0 := by
  simp [generator, vm, monomial_eq_zero]

private lemma gen_deg {n i j : ℕ} (h : i + j = n) : (generator n i j h).1.totalDegree = n := by
  simp [generator, vm, totalDegree_monomial _ one_ne_zero, total_as_deg, h]

private lemma gen_irred {n i j : ℕ} (hn : 0 < n) (h : i + j = n) :
    Irreducible (generator n i j h) := by
  refine ⟨?_, ?_⟩
  · intro hu
    have hu' := hu.map (veroneseChart n).subtype
    have hd := (isUnit_iff_totalDegree_of_isReduced.mp hu').2
    change (generator n i j h).1.totalDegree = 0 at hd
    rw [gen_deg] at hd
    omega
  · intro u v huv
    have he := congrArg (fun p : veroneseChart n => p.1) huv
    change (generator n i j h).1 = u.1 * v.1 at he
    have hp : u.1 * v.1 ≠ 0 := he ▸ gen_ne h
    have hu := left_ne_zero_of_mul hp
    have hv := right_ne_zero_of_mul hp
    have hd := congrArg totalDegree he
    rw [gen_deg, totalDegree_mul_of_isDomain hu hv] at hd
    by_cases hz : u.1.totalDegree = 0
    · exact Or.inl (unit_of_degree_zero u hu hz)
    · have hge := Nat.le_of_dvd (Nat.pos_of_ne_zero hz) (dvd_total u)
      exact Or.inr (unit_of_degree_zero v hv (by omega))

private lemma gen_ndvd {n i j : ℕ} (ha : n + 0 = n) (h : i + j = n) (hi : i < n) :
    ¬ generator n n 0 ha ∣ generator n i j h := by
  rintro ⟨q, hq⟩
  have he := congrArg (fun p : veroneseChart n => coeff (ex2 i j) p.1) hq
  change coeff (ex2 i j) (monomial (ex2 i j) 1) =
    coeff (ex2 i j) (monomial (ex2 n 0) 1 * q.1) at he
  rw [coeff_monomial, if_pos rfl, coeff_mul] at he
  have hz : (∑ x ∈ Finset.antidiagonal (ex2 i j),
      coeff x.1 (monomial (ex2 n 0) (1 : ℚ)) * coeff x.2 q.1) = 0 := by
    apply Finset.sum_eq_zero
    intro x hx
    by_contra hh
    have h1 := supp_mono (mem_support_iff.mpr (left_ne_zero_of_mul hh))
    have h2 := congrArg (fun m : Ex 2 => m 0) (Finset.mem_antidiagonal.mp hx)
    simp [Finsupp.add_apply, ← h1] at h2
    omega
  exact one_ne_zero (he.trans hz)

private lemma nonfactorial (n : ℕ) (hn : 2 ≤ n) :
    ∃ a b c d : veroneseChart n,
      a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ d ≠ 0 ∧
      Irreducible a ∧ Irreducible b ∧ Irreducible c ∧ Irreducible d ∧
      a * b = c * d ∧ ¬ a ∣ c ∧ ¬ a ∣ d := by
  have ha : n + 0 = n := Nat.add_zero n
  have hb : 0 + n = n := Nat.zero_add n
  have hc : (n - 1) + 1 = n := by omega
  have hd : 1 + (n - 1) = n := by omega
  have nz {i j : ℕ} (h : i + j = n) : generator n i j h ≠ 0 :=
    fun he => gen_ne h (congrArg Subtype.val he)
  have hir {i j : ℕ} (h : i + j = n) := gen_irred (by omega : 0 < n) h
  refine ⟨generator n n 0 ha, generator n 0 n hb, generator n (n - 1) 1 hc,
    generator n 1 (n - 1) hd, nz ha, nz hb, nz hc, nz hd, hir ha, hir hb, hir hc, hir hd,
    ?_, gen_ndvd ha hc (by omega), gen_ndvd ha hd (by omega)⟩
  apply Subtype.ext
  change monomial (ex2 n 0) (1 : ℚ) * monomial (ex2 0 n) 1 =
    monomial (ex2 (n - 1) 1) 1 * monomial (ex2 1 (n - 1)) 1
  simp only [monomial_mul, mul_one]
  apply congrArg (fun m : Ex 2 => monomial m (1 : ℚ))
  apply Finsupp.ext
  intro i
  fin_cases i <;> simp [Finsupp.add_apply, hc, hd]

end
end OMA.Mo308960Proof

open OMA.S_mo_308960 OMA.Mo308960Proof in
theorem OMA.solution : type_of% @OMA.S_mo_308960.main := by
  refine ⟨?_, ?_, weight_ok, proj_zero, ?_, ?_, weight_ok, ?_, ?_, ?_⟩
  · intro A _ g hg
    refine ⟨?_, fun _ _ hm hn => scale_comp g hm hn, ?_⟩
    · funext d a
      simpa only [one_mul] using scale_at g Nat.zero_lt_one d a
    · intro m hm
      refine ⟨scale_ok hg hm, ?_, scale_point g hm, ?_⟩
      · intro a
        simp [isIrrelevant, scaleGrading]
      · intro d f k a hf
        constructor
        · change scaleGrading m g (m * d) f = f
          rwa [scale_at g hm]
        · change scaleGrading m g (k * (m * d)) a = a ↔ g (k * d) a = a
          rw [show k * (m * d) = m * (k * d) by ac_rfl, scale_at g hm]
  · intro A _ g₁ g₂ _ _ hi P hp hh
    obtain ⟨h0, ha, hm, h1, hpr, _, x, hx, hnx⟩ := hp
    exact ⟨h0, ha, hm, h1, hpr, hh, x, hi x hx, hnx⟩
  · intro a _
    refine ⟨fun P hp h => proj_cover a 0 P hp h (fun hn => (hn rfl).elim), ?_⟩
    intro p j _
    simp
  · intro a b ha _
    refine ⟨?_, chart2_bridge a b, chart2_equiv a b ha⟩
    intro P hp
    by_cases h : P (MvPolynomial.X 0)
    · exact Or.inr (fun hh => proj_cover a b P hp h (fun _ => hh))
    · exact Or.inl h
  · intro n hn
    refine ⟨chartX_lift n, chartZ_bridge n, cot n, map_add (cot n), ?_, cot_surj hn, ?_⟩
    · intro c p
      exact cot_mul n c p
    · exact cot_kernel hn
  · intro m n hm hn e he
    exact dimension_eq hm hn e he
  · intro n hn
    obtain ⟨a, b, c, d, ha, hb, hc, hd, ia, ib, ic, id, he, hnc, hnd⟩ := nonfactorial n hn
    exact ⟨a, b, c, d, ha, hb, hc, hd, ia.not_isUnit, ib.not_isUnit, ic.not_isUnit, id.not_isUnit,
      fun _ _ h => ia.isUnit_or_isUnit h, fun _ _ h => ib.isUnit_or_isUnit h,
      fun _ _ h => ic.isUnit_or_isUnit h, fun _ _ h => id.isUnit_or_isUnit h, he, hnc, hnd⟩
