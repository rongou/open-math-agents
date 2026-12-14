import OMAReductions.R_wp_orchard_planting_problem_R2

-- Credit: @longvvy

open OMA.S_wp_orchard_planting_problem
open scoped Classical BigOperators

namespace OrchardBGS

private noncomputable def θ (n k : ℕ) : ℝ := (k : ℝ) * Real.pi / (n : ℝ)

private noncomputable def denom (x : ℝ) : ℝ := 2 * Real.sin x + Real.cos x

private noncomputable def pt (n k : ℕ) : Plane :=
  !₂[Real.sin (θ n k) / denom (θ n k), Real.sin (3 * θ n k) / denom (θ n k)]

private lemma complex_cos_sin_pow (x : ℝ) :
    ∀ m : ℕ, (⟨Real.cos x, Real.sin x⟩ : ℂ) ^ m = ⟨Real.cos (m * x), Real.sin (m * x)⟩
  | 0 => Complex.ext (by simp) (by simp)
  | m + 1 => by
    rw [pow_succ, complex_cos_sin_pow x m]
    have hmul : ((m + 1 : ℕ) : ℝ) * x = (m : ℝ) * x + x := by push_cast; ring
    apply Complex.ext
    · rw [Complex.mul_re, hmul, Real.cos_add]
    · rw [Complex.mul_im, hmul, Real.sin_add]; ring

private def zpow34 : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | m + 1 => let p := zpow34 m; (3 * p.1 + 4 * p.2, 3 * p.2 - 4 * p.1)

private lemma zpow34_cast (m : ℕ) :
    ((zpow34 m).1 : ℂ) + ((zpow34 m).2 : ℂ) * Complex.I = (3 - 4 * Complex.I : ℂ) ^ m := by
  induction m with
  | zero => simp [zpow34]
  | succ m ih =>
    rw [pow_succ, ← ih]
    simp only [zpow34, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_ofNat]
    apply Complex.ext <;> simp <;> ring

private lemma zpow34_mod5 (m : ℕ) (hm : 0 < m) :
    (zpow34 m).1 % 5 = 3 ∧ (zpow34 m).2 % 5 = 1 := by
  induction m with
  | zero => omega
  | succ m ih =>
    rcases m with _ | m
    · simp [zpow34]
    · obtain ⟨h1, h2⟩ := ih (Nat.succ_pos m)
      change (3 * (zpow34 (m + 1)).1 + 4 * (zpow34 (m + 1)).2) % 5 = 3 ∧
        (3 * (zpow34 (m + 1)).2 - 4 * (zpow34 (m + 1)).1) % 5 = 1
      constructor
      · rw [Int.add_emod, Int.mul_emod, Int.mul_emod (4 : ℤ), h1, h2]; norm_num
      · rw [Int.sub_emod, Int.mul_emod, Int.mul_emod (4 : ℤ), h1, h2]; norm_num

private lemma denom_ne_zero {n k : ℕ} (hn : 0 < n) : denom (θ n k) ≠ 0 := by
  intro h0
  have hcos : Real.cos (θ n k) = -2 * Real.sin (θ n k) := by
    linarith [show denom (θ n k) = 2 * Real.sin (θ n k) + Real.cos (θ n k) from rfl]
  have hsq : Real.sin (θ n k) ^ 2 + Real.cos (θ n k) ^ 2 = 1 := Real.sin_sq_add_cos_sq (θ n k)
  have hsin2 : Real.sin (θ n k) ^ 2 = 1 / 5 := by rw [hcos] at hsq; linarith
  have hcos2 : Real.cos (2 * θ n k) = 3 / 5 := by
    rw [Real.cos_two_mul, hcos]; linarith [hsin2]
  have hsin2t : Real.sin (2 * θ n k) = -4 / 5 := by
    rw [Real.sin_two_mul, hcos]; linarith [hsin2]
  let u : ℂ := ⟨Real.cos (2 * θ n k), Real.sin (2 * θ n k)⟩
  have hu5 : (5 : ℂ) * u = (3 - 4 * Complex.I : ℂ) := by
    apply Complex.ext
    · simp [u, hcos2]; norm_num
    · simp [u, hsin2t]; norm_num
  have hun : u ^ n = 1 := by
    rw [complex_cos_sin_pow]
    have hmul : (n : ℝ) * (2 * θ n k) = ((2 * k : ℕ) : ℝ) * Real.pi := by
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
      simp only [θ, Nat.cast_mul, Nat.cast_ofNat]
      field_simp
    rw [hmul]
    apply Complex.ext
    · simp only [Real.cos_nat_mul_pi, Complex.one_re, pow_mul]
      norm_num
    · simp only [Real.sin_nat_mul_pi, Complex.one_im]
  have hpow : (3 - 4 * Complex.I : ℂ) ^ n = (5 : ℂ) ^ n := by
    rw [← hu5, mul_pow, hun, mul_one]
  rw [← zpow34_cast] at hpow
  have him := congrArg Complex.im hpow
  have h5im : ((5 : ℂ) ^ n).im = 0 := by norm_cast
  rw [h5im] at him
  simp at him
  have hbz : (zpow34 n).2 = 0 := by exact_mod_cast him
  have hmod := (zpow34_mod5 n hn).2
  omega

private lemma theta_sub_pos_lt_pi {n : ℕ} (hn : 0 < n) {i j : Fin n} (hij : i.val < j.val) :
    0 < θ n j.val - θ n i.val ∧ θ n j.val - θ n i.val < Real.pi := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hijR : (i.val : ℝ) < j.val := Nat.cast_lt.mpr hij
  have hjR : (j.val : ℝ) < n := Nat.cast_lt.mpr j.isLt
  have hiR : (0 : ℝ) ≤ i.val := Nat.cast_nonneg _
  have hdiff : θ n j.val - θ n i.val = ((j.val : ℝ) - i.val) * Real.pi / n := by
    simp only [θ]; ring
  rw [hdiff]
  constructor
  · positivity
  · rw [div_lt_iff₀ hn0]
    nlinarith [Real.pi_pos]

private lemma pt_inj {n : ℕ} (hn : 0 < n) : Function.Injective (fun i : Fin n => pt n i.val) := by
  intro i j hij
  have h0 : (pt n i.val) 0 = (pt n j.val) 0 := congrArg (fun p : Plane => p 0) hij
  simp only [pt, Matrix.cons_val_zero] at h0
  have di := denom_ne_zero (k := i.val) hn
  have dj := denom_ne_zero (k := j.val) hn
  have hcross : Real.sin (θ n i.val) * denom (θ n j.val) =
      Real.sin (θ n j.val) * denom (θ n i.val) :=
    (div_eq_div_iff di dj).mp h0
  have hsin_sub : Real.sin (θ n j.val - θ n i.val) = 0 := by
    rw [Real.sin_sub]
    dsimp [denom] at hcross
    linarith
  rcases lt_trichotomy i.val j.val with hlt | heq | hgt
  · obtain ⟨hp, hl⟩ := theta_sub_pos_lt_pi hn hlt
    exact absurd hsin_sub (Real.sin_pos_of_pos_of_lt_pi hp hl).ne'
  · exact Fin.ext heq
  · have hsin_sub' : Real.sin (θ n i.val - θ n j.val) = 0 := by
      rw [← neg_sub (θ n j.val) (θ n i.val), Real.sin_neg, hsin_sub, neg_zero]
    obtain ⟨hp, hl⟩ := theta_sub_pos_lt_pi hn hgt
    exact absurd hsin_sub' (Real.sin_pos_of_pos_of_lt_pi hp hl).ne'

private def det2 (u v : Plane) : ℝ := u 0 * v 1 - u 1 * v 0

private lemma collinear_iff_det2_eq_zero {p q r : Plane} (hpq : p ≠ q) :
    Collinear ℝ ({p, q, r} : Set Plane) ↔ det2 (q - p) (r - p) = 0 := by
  constructor
  · intro hcol
    rw [collinear_iff_of_mem (Set.mem_insert p {q, r})] at hcol
    obtain ⟨v, hv⟩ := hcol
    obtain ⟨tq, htq⟩ := hv q (by simp)
    obtain ⟨tr, htr⟩ := hv r (by simp)
    have hqp : q - p = tq • v := by rw [htq, vadd_eq_add, add_sub_cancel_right]
    have hrp : r - p = tr • v := by rw [htr, vadd_eq_add, add_sub_cancel_right]
    rw [hqp, hrp]
    simp only [det2, PiLp.smul_apply, smul_eq_mul]
    ring
  · intro hdet
    rw [collinear_iff_of_mem (Set.mem_insert p {q, r})]
    have hne : q - p ≠ 0 := sub_ne_zero.mpr hpq.symm
    have hcoord : (q - p) 0 ≠ 0 ∨ (q - p) 1 ≠ 0 := by
      by_contra h
      rw [not_or, not_not, not_not] at h
      apply hne
      ext i; fin_cases i <;> simp [h.1, h.2]
    have hdet' : (q 0 - p 0) * (r 1 - p 1) = (q 1 - p 1) * (r 0 - p 0) := by
      simpa only [det2, PiLp.sub_apply, sub_eq_zero] using hdet
    rcases hcoord with h0 | h1
    · have hq0 : q 0 - p 0 ≠ 0 := by simpa only [PiLp.sub_apply] using h0
      refine ⟨q - p, fun x hx => ?_⟩
      rcases Set.mem_insert_iff.mp hx with rfl | hx
      · exact ⟨0, by simp⟩
      · rcases Set.mem_insert_iff.mp hx with rfl | hx
        · exact ⟨1, by simp⟩
        · rw [Set.mem_singleton_iff] at hx; subst hx
          refine ⟨(x 0 - p 0) / (q 0 - p 0), ?_⟩
          ext i
          match i with
          | 0 =>
            simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply]
            field_simp [hq0]; ring
          | 1 =>
            simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply]
            field_simp [hq0]; linarith [hdet']
    · have hq1 : q 1 - p 1 ≠ 0 := by simpa only [PiLp.sub_apply] using h1
      refine ⟨q - p, fun x hx => ?_⟩
      rcases Set.mem_insert_iff.mp hx with rfl | hx
      · exact ⟨0, by simp⟩
      · rcases Set.mem_insert_iff.mp hx with rfl | hx
        · exact ⟨1, by simp⟩
        · rw [Set.mem_singleton_iff] at hx; subst hx
          refine ⟨(x 1 - p 1) / (q 1 - p 1), ?_⟩
          ext i
          match i with
          | 0 =>
            simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply]
            field_simp [hq1]; linarith [hdet']
          | 1 =>
            simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply]
            field_simp [hq1]; ring

private lemma det3_trig_identity (a b c : ℝ) :
    Real.cos a * (Real.sin b * Real.sin (3 * c) - Real.sin (3 * b) * Real.sin c) -
    Real.sin a * (Real.cos b * Real.sin (3 * c) - Real.sin (3 * b) * Real.cos c) +
    Real.sin (3 * a) * (Real.cos b * Real.sin c - Real.sin b * Real.cos c) =
      -4 * Real.sin (a - b) * Real.sin (b - c) * Real.sin (c - a) * Real.sin (a + b + c) := by
  have hc3 (x : ℝ) : Real.cos x ^ 3 = Real.cos x * (1 - Real.sin x ^ 2) := by
    rw [pow_succ, Real.cos_sq']; ring
  rw [Real.sin_three_mul, Real.sin_three_mul, Real.sin_three_mul,
    Real.sin_sub, Real.sin_sub, Real.sin_sub,
    show a + b + c = (a + b) + c from rfl, Real.sin_add, Real.sin_add, Real.cos_add]
  ring_nf
  simp only [Real.cos_sq', hc3]
  ring

private lemma det2_pt_eq {n : ℕ} (hn : 0 < n) (i j k : ℕ) :
    det2 (pt n j - pt n i) (pt n k - pt n i) =
      -4 * Real.sin (θ n i - θ n j) * Real.sin (θ n j - θ n k) *
        Real.sin (θ n k - θ n i) * Real.sin (θ n i + θ n j + θ n k) /
        (denom (θ n i) * denom (θ n j) * denom (θ n k)) := by
  have di := denom_ne_zero (k := i) hn
  have dj := denom_ne_zero (k := j) hn
  have dk := denom_ne_zero (k := k) hn
  rw [← det3_trig_identity (θ n i) (θ n j) (θ n k)]
  simp only [det2, pt, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  change (Real.sin (θ n j) / denom (θ n j) - Real.sin (θ n i) / denom (θ n i)) *
      (Real.sin (3 * θ n k) / denom (θ n k) - Real.sin (3 * θ n i) / denom (θ n i)) -
    (Real.sin (3 * θ n j) / denom (θ n j) - Real.sin (3 * θ n i) / denom (θ n i)) *
      (Real.sin (θ n k) / denom (θ n k) - Real.sin (θ n i) / denom (θ n i)) = _
  field_simp
  dsimp [denom]
  ring

private lemma sin_theta_sub_ne_zero {n : ℕ} (hn : 0 < n) {i j : Fin n} (hij : i ≠ j) :
    Real.sin (θ n i.val - θ n j.val) ≠ 0 := by
  rcases lt_trichotomy i.val j.val with hlt | heq | hgt
  · rw [← neg_sub (θ n j.val) (θ n i.val), Real.sin_neg, neg_ne_zero]
    obtain ⟨hp, hl⟩ := theta_sub_pos_lt_pi hn hlt
    exact (Real.sin_pos_of_pos_of_lt_pi hp hl).ne'
  · exact absurd (Fin.ext heq) hij
  · obtain ⟨hp, hl⟩ := theta_sub_pos_lt_pi hn hgt
    exact (Real.sin_pos_of_pos_of_lt_pi hp hl).ne'

private lemma sin_theta_sum_eq_zero_iff {n : ℕ} (hn : 0 < n) (i j k : Fin n) :
    Real.sin (θ n i.val + θ n j.val + θ n k.val) = 0 ↔
      (i.val + j.val + k.val) % n = 0 := by
  have hsum : θ n i.val + θ n j.val + θ n k.val =
      ((i.val + j.val + k.val : ℕ) : ℝ) * Real.pi / (n : ℝ) := by
    simp only [θ, Nat.cast_add]; ring
  rw [hsum, Real.sin_eq_zero_iff]
  constructor
  · rintro ⟨m, hm⟩
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hreal : (m : ℝ) * n = (i.val + j.val + k.val : ℕ) := by
      have h1 : (m : ℝ) * Real.pi * n = ((i.val + j.val + k.val : ℕ) : ℝ) * Real.pi := by
        calc (m : ℝ) * Real.pi * n
            = (((i.val + j.val + k.val : ℕ) : ℝ) * Real.pi / n) * n := by rw [hm]
          _ = ((i.val + j.val + k.val : ℕ) : ℝ) * Real.pi := div_mul_cancel₀ _ hn0
      exact mul_right_cancel₀ hpi (by linarith)
    have hint : m * (n : ℤ) = (i.val + j.val + k.val : ℕ) := by exact_mod_cast hreal
    have hdvd : (n : ℤ) ∣ ((i.val + j.val + k.val : ℕ) : ℤ) := ⟨m, by linarith⟩
    exact Nat.mod_eq_zero_of_dvd (Int.natCast_dvd_natCast.mp hdvd)
  · intro hmod
    obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero hmod
    refine ⟨(q : ℤ), ?_⟩
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have hq' : ((i.val + j.val + k.val : ℕ) : ℝ) = (n : ℝ) * (q : ℝ) := by exact_mod_cast hq
    rw [hq', Int.cast_natCast]
    field_simp

private lemma collinear_pt_iff {n : ℕ} (hn : 0 < n) {i j k : Fin n}
    (hij : i ≠ j) (hjk : j ≠ k) (hki : k ≠ i) :
    Collinear ℝ ({pt n i.val, pt n j.val, pt n k.val} : Set Plane) ↔
      (i.val + j.val + k.val) % n = 0 := by
  have hpij : pt n i.val ≠ pt n j.val := fun h => hij (pt_inj hn h)
  rw [collinear_iff_det2_eq_zero hpij, det2_pt_eq hn]
  have di := denom_ne_zero (k := i.val) hn
  have dj := denom_ne_zero (k := j.val) hn
  have dk := denom_ne_zero (k := k.val) hn
  have s1 := sin_theta_sub_ne_zero hn hij
  have s2 := sin_theta_sub_ne_zero hn hjk
  have s3 := sin_theta_sub_ne_zero hn hki
  have hden : denom (θ n i.val) * denom (θ n j.val) * denom (θ n k.val) ≠ 0 :=
    mul_ne_zero (mul_ne_zero di dj) dk
  rw [div_eq_zero_iff]
  simp only [hden, or_false, mul_eq_zero, neg_eq_zero, OfNat.ofNat_ne_zero, false_or, s1, s2, s3]
  exact sin_theta_sum_eq_zero_iff hn i j k

private lemma add_neg_mod_eq_zero {n a b : ℕ} (hn : 0 < n) :
    (a + b + (n - (a + b) % n) % n) % n = 0 := by
  have hmod : (a + b) % n < n := Nat.mod_lt _ hn
  rw [Nat.add_mod (a + b), Nat.mod_mod]
  by_cases h0 : (a + b) % n = 0
  · simp [h0]
  · have hlt : n - (a + b) % n < n := by omega
    rw [Nat.mod_eq_of_lt hlt]
    have hsum : (a + b) % n + (n - (a + b) % n) = n := by omega
    rw [hsum, Nat.mod_self]

private lemma unique_mod_partner {n a b c d : ℕ} (hc : c < n) (hd : d < n)
    (h1 : (a + b + c) % n = 0) (h2 : (a + b + d) % n = 0) : c = d := by
  obtain ⟨q1, hq1⟩ := Nat.dvd_of_mod_eq_zero h1
  obtain ⟨q2, hq2⟩ := Nat.dvd_of_mod_eq_zero h2
  have hdiff : ((c : ℤ) - d) = (n : ℤ) * ((q1 : ℤ) - q2) := by
    have : (a : ℤ) + b + c = n * q1 := by exact_mod_cast hq1
    have : (a : ℤ) + b + d = n * q2 := by exact_mod_cast hq2
    linarith
  have hlt : (q1 : ℤ) - q2 < 1 := by nlinarith
  have hgt : -1 < (q1 : ℤ) - q2 := by nlinarith
  have hq : (q1 : ℤ) - q2 = 0 := by omega
  rw [hq, mul_zero] at hdiff
  omega

private noncomputable def S3Set (n : ℕ) : Finset (Finset (Fin n)) :=
  (Finset.univ : Finset (Fin n)).powersetCard 3 |>.filter
    (fun T => (∑ x ∈ T, x.val) % n = 0)

private noncomputable def T3Set (n : ℕ) : Finset (Fin n × Fin n × Fin n) :=
  (Finset.univ : Finset (Fin n × Fin n × Fin n)).filter
    (fun t => t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.1 ≠ t.2.2 ∧
      (t.1.val + t.2.1.val + t.2.2.val) % n = 0)

private noncomputable def AllSet (n : ℕ) : Finset (Fin n × Fin n × Fin n) :=
  (Finset.univ : Finset (Fin n × Fin n × Fin n)).filter
    (fun t => (t.1.val + t.2.1.val + t.2.2.val) % n = 0)

private noncomputable def BadSet (n : ℕ) : Finset (Fin n × Fin n × Fin n) :=
  (AllSet n).filter (fun t => t.1 = t.2.1 ∨ t.2.1 = t.2.2 ∨ t.1 = t.2.2)

private noncomputable def B0Set (n : ℕ) : Finset (Fin n × Fin n × Fin n) :=
  (AllSet n).filter (fun t => t.1 = t.2.1 ∧ t.2.1 = t.2.2)

private noncomputable def B1Set (n : ℕ) : Finset (Fin n × Fin n × Fin n) :=
  (AllSet n).filter (fun t => t.1 = t.2.1 ∧ t.2.1 ≠ t.2.2)

private noncomputable def B2Set (n : ℕ) : Finset (Fin n × Fin n × Fin n) :=
  (AllSet n).filter (fun t => t.2.1 = t.2.2 ∧ t.1 ≠ t.2.1)

private noncomputable def B3Set (n : ℕ) : Finset (Fin n × Fin n × Fin n) :=
  (AllSet n).filter (fun t => t.1 = t.2.2 ∧ t.1 ≠ t.2.1)

private lemma S3_fiber_card (n : ℕ) (A : Finset (Fin n)) (hA : A ∈ S3Set n) :
    ((T3Set n).filter (fun t => ({t.1, t.2.1, t.2.2} : Finset (Fin n)) = A)).card = 6 := by
  simp only [S3Set, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hA
  obtain ⟨hcard, hsum⟩ := hA
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hcard
  have hsum_eq : (∑ x ∈ ({a, b, c} : Finset (Fin n)), x.val) = a.val + b.val + c.val := by
    rw [Finset.sum_insert, Finset.sum_pair hbc]
    · ring
    · simp [hab, hac]
  rw [hsum_eq] at hsum
  let L : Finset (Fin n × Fin n × Fin n) :=
    {(a, b, c), (a, c, b), (b, a, c), (b, c, a), (c, a, b), (c, b, a)}
  have heq : (T3Set n).filter (fun t => ({t.1, t.2.1, t.2.2} : Finset (Fin n)) = {a, b, c}) = L := by
    ext ⟨x, y, z⟩
    simp only [Finset.mem_filter, T3Set, Finset.mem_univ, true_and, L,
      Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨hxy, hyz, hxz, _⟩, hf⟩
      have hx : x ∈ ({a, b, c} : Finset (Fin n)) := hf ▸ by simp
      have hy : y ∈ ({a, b, c} : Finset (Fin n)) := hf ▸ by simp
      have hz : z ∈ ({a, b, c} : Finset (Fin n)) := hf ▸ by simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy hz
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
        rcases hz with rfl | rfl | rfl <;> simp_all
    · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
      · exact ⟨⟨hab, hbc, hac, hsum⟩, rfl⟩
      · refine ⟨⟨hac, hbc.symm, hab, by rw [← hsum]; ring_nf⟩, ?_⟩
        ext u; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      · refine ⟨⟨hab.symm, hac, hbc, by rw [← hsum]; ring_nf⟩, ?_⟩
        ext u; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      · refine ⟨⟨hbc, hac.symm, hab.symm, by rw [← hsum]; ring_nf⟩, ?_⟩
        ext u; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      · refine ⟨⟨hac.symm, hab, hbc.symm, by rw [← hsum]; ring_nf⟩, ?_⟩
        ext u; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      · refine ⟨⟨hbc.symm, hab.symm, hac.symm, by rw [← hsum]; ring_nf⟩, ?_⟩
        ext u; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  rw [heq]
  simp [L, hab, hac, hbc, hab.symm, hac.symm, hbc.symm]

private lemma orchard_arith (n c : ℕ) (hn : 3 ≤ n)
    (h0 : n % 3 = 0 → 6 * c = n * n - (3 * n - 2 * 3))
    (h1 : n % 3 ≠ 0 → 6 * c = n * n - (3 * n - 2 * 1)) :
    c = n * (n - 3) / 6 + 1 := by
  have hmul_eq : n * (n - 3) + 3 * n = n * n := by
    rw [Nat.mul_comm 3 n, ← Nat.mul_add, Nat.sub_add_cancel hn]
  by_cases h3 : n % 3 = 0
  · have hc : 6 * c = n * (n - 3) + 6 := by
      have := h0 h3
      omega
    have h6 : n * (n - 3) % 6 = 0 := by
      rw [Nat.mul_mod]
      have : n % 6 = 0 ∨ n % 6 = 3 := by omega
      rcases this with h | h
      · simp [h]
      · have : (n - 3) % 6 = 0 := by omega
        simp [h, this]
    omega
  · have hc : 6 * c = n * (n - 3) + 2 := by
      have := h1 h3
      omega
    have h6 : n * (n - 3) % 6 = 4 := by
      rw [Nat.mul_mod]
      have : n % 6 = 1 ∨ n % 6 = 2 ∨ n % 6 = 4 ∨ n % 6 = 5 := by omega
      rcases this with h | h | h | h
      · have : (n - 3) % 6 = 4 := by omega
        simp [h, this]
      · have : (n - 3) % 6 = 5 := by omega
        simp [h, this]
      · have : (n - 3) % 6 = 1 := by omega
        simp [h, this]
      · have : (n - 3) % 6 = 2 := by omega
        simp [h, this]
    omega

private lemma count_zero_triples (n : ℕ) (hn : 3 ≤ n) :
    (S3Set n).card = n * (n - 3) / 6 + 1 := by
  have hn0 : 0 < n := by omega
  let f : Fin n × Fin n × Fin n → Finset (Fin n) := fun t => {t.1, t.2.1, t.2.2}
  have hf_mem : ∀ t ∈ T3Set n, f t ∈ S3Set n := by
    intro ⟨a, b, c⟩ ht
    simp only [T3Set, Finset.mem_filter, Finset.mem_univ, true_and] at ht
    rcases ht with ⟨hab, hbc, hac, hsum⟩
    have hcard : ({a, b, c} : Finset (Fin n)).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair hbc]
      simp [hab, hac]
    have hsum' : (∑ x ∈ ({a, b, c} : Finset (Fin n)), x.val) = a.val + b.val + c.val := by
      rw [Finset.sum_insert, Finset.sum_pair hbc]
      · ring
      · simp [hab, hac]
    simp only [S3Set, f, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
    exact ⟨hcard, by rw [hsum', hsum]⟩
  have hT3_eq : (T3Set n).card = 6 * (S3Set n).card := by
    rw [Finset.card_eq_sum_card_fiberwise hf_mem]
    rw [Finset.sum_congr rfl (fun A hA => S3_fiber_card n A hA)]
    simp [mul_comm]
  have hAll_card : (AllSet n).card = n * n := by
    let g : Fin n × Fin n → Fin n × Fin n × Fin n := fun p =>
      (p.1, p.2, ⟨(n - (p.1.val + p.2.val) % n) % n, Nat.mod_lt _ hn0⟩)
    have hbij : (AllSet n).card = (Finset.univ : Finset (Fin n × Fin n)).card := by
      refine (Finset.card_bij (fun p _ => g p) ?_ ?_ ?_).symm
      · intro ⟨i, j⟩ _
        simp only [AllSet, g, Finset.mem_filter, Finset.mem_univ, true_and]
        exact add_neg_mod_eq_zero hn0
      · intro ⟨i₁, j₁⟩ _ ⟨i₂, j₂⟩ _ h
        simp only [g, Prod.mk.injEq] at h
        exact Prod.ext h.1 h.2.1
      · intro ⟨i, j, k⟩ hk
        simp only [AllSet, Finset.mem_filter, Finset.mem_univ, true_and] at hk
        refine ⟨(i, j), Finset.mem_univ _, ?_⟩
        simp only [g, Prod.mk.injEq, true_and]
        ext
        exact unique_mod_partner (Nat.mod_lt _ hn0) k.isLt (add_neg_mod_eq_zero hn0) hk
    rw [hbij, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
  have hpart : (AllSet n).card = (T3Set n).card + (BadSet n).card := by
    have hdisj : Disjoint (T3Set n) (BadSet n) := by
      rw [Finset.disjoint_left]
      intro t ht hb
      simp only [T3Set, BadSet, AllSet, Finset.mem_filter, Finset.mem_univ, true_and] at ht hb
      rcases ht with ⟨h1, h2, h3, _⟩
      rcases hb with ⟨_, h | h | h⟩ <;> contradiction
    have hunion : T3Set n ∪ BadSet n = AllSet n := by
      ext t
      simp only [Finset.mem_union, T3Set, BadSet, AllSet, Finset.mem_filter, Finset.mem_univ,
        true_and]
      tauto
    rw [← hunion, Finset.card_union_of_disjoint hdisj]
  have hBad_eq : BadSet n = B0Set n ∪ B1Set n ∪ B2Set n ∪ B3Set n := by
    ext ⟨x, y, z⟩
    simp only [BadSet, B0Set, B1Set, B2Set, B3Set, Finset.mem_union, Finset.mem_filter]
    tauto
  have hd01 : Disjoint (B0Set n) (B1Set n) := Finset.disjoint_left.mpr fun t h0 h1 => by
    simp only [B0Set, B1Set, Finset.mem_filter] at h0 h1; exact h1.2.2 h0.2.2
  have hd012 : Disjoint (B0Set n ∪ B1Set n) (B2Set n) :=
    Finset.disjoint_left.mpr fun t h01 h2 => by
      simp only [Finset.mem_union, B0Set, B1Set, B2Set, Finset.mem_filter] at h01 h2
      rcases h01 with h0 | h1
      · exact h2.2.2 h0.2.1
      · exact h2.2.2 h1.2.1
  have hd0123 : Disjoint (B0Set n ∪ B1Set n ∪ B2Set n) (B3Set n) :=
    Finset.disjoint_left.mpr fun t h012 h3 => by
      simp only [Finset.mem_union, B0Set, B1Set, B2Set, B3Set, Finset.mem_filter] at h012 h3
      rcases h012 with (h0 | h1) | h2
      · exact h3.2.2 h0.2.1
      · exact h3.2.2 h1.2.1
      · exact h3.2.2 (h3.2.1.trans h2.2.1.symm)
  have hBad_card : (BadSet n).card =
      (B0Set n).card + (B1Set n).card + (B2Set n).card + (B3Set n).card := by
    rw [hBad_eq, Finset.card_union_of_disjoint hd0123, Finset.card_union_of_disjoint hd012,
      Finset.card_union_of_disjoint hd01]
  have hB12 : (B1Set n).card = (B2Set n).card := by
    refine Finset.card_bij (fun t _ => (t.2.2, t.1, t.2.1)) ?_ ?_ ?_
    · intro ⟨x, y, z⟩ ht
      simp only [B1Set, B2Set, AllSet, Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
      exact ⟨by rw [← ht.1]; ring_nf, ht.2.1, fun h => ht.2.2 (h.trans ht.2.1).symm⟩
    · intro ⟨x₁, y₁, z₁⟩ _ ⟨x₂, y₂, z₂⟩ _ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext h.2.1 (Prod.ext h.2.2 h.1)
    · intro ⟨x, y, z⟩ ht
      simp only [B2Set, AllSet, Finset.mem_filter, Finset.mem_univ, true_and] at ht
      refine ⟨(y, z, x), ?_, rfl⟩
      simp only [B1Set, AllSet, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨by rw [← ht.1]; ring_nf, ht.2.1, fun h => ht.2.2 (h.symm.trans ht.2.1.symm)⟩
  have hB13 : (B1Set n).card = (B3Set n).card := by
    refine Finset.card_bij (fun t _ => (t.1, t.2.2, t.2.1)) ?_ ?_ ?_
    · intro ⟨x, y, z⟩ ht
      simp only [B1Set, B3Set, AllSet, Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
      exact ⟨by rw [← ht.1]; ring_nf, ht.2.1, ht.2.1 ▸ ht.2.2⟩
    · intro ⟨x₁, y₁, z₁⟩ _ ⟨x₂, y₂, z₂⟩ _ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext h.1 (Prod.ext h.2.2 h.2.1)
    · intro ⟨x, y, z⟩ ht
      simp only [B3Set, AllSet, Finset.mem_filter, Finset.mem_univ, true_and] at ht
      refine ⟨(x, z, y), ?_, rfl⟩
      simp only [B1Set, AllSet, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨by rw [← ht.1]; ring_nf, ht.2.1, ht.2.1 ▸ ht.2.2⟩
  have hB01_card : (B0Set n).card + (B1Set n).card = n := by
    rw [← Finset.card_union_of_disjoint hd01]
    have hU : B0Set n ∪ B1Set n = (AllSet n).filter (fun t => t.1 = t.2.1) := by
      ext t; simp only [Finset.mem_union, B0Set, B1Set, Finset.mem_filter]; tauto
    have hcard_univ : ((AllSet n).filter (fun t => t.1 = t.2.1)).card =
        (Finset.univ : Finset (Fin n)).card := by
      refine Finset.card_bij (fun t _ => t.1) ?_ ?_ ?_
      · intro t _; exact Finset.mem_univ _
      · intro ⟨x₁, y₁, z₁⟩ h₁ ⟨x₂, y₂, z₂⟩ h₂ (hx : x₁ = x₂)
        simp only [Finset.mem_filter, AllSet, Finset.mem_univ, true_and] at h₁ h₂
        subst hx
        have hy : y₁ = y₂ := h₁.2.symm.trans h₂.2
        subst hy
        have hz : z₁ = z₂ := Fin.ext (unique_mod_partner z₁.isLt z₂.isLt h₁.1 h₂.1)
        exact Prod.ext rfl (Prod.ext rfl hz)
      · intro x _
        refine ⟨(x, x, ⟨(n - (x.val + x.val) % n) % n, Nat.mod_lt _ hn0⟩), ?_, rfl⟩
        simp only [Finset.mem_filter, AllSet, Finset.mem_univ, true_and]
        exact ⟨add_neg_mod_eq_zero hn0, trivial⟩
    rw [hU, hcard_univ, Finset.card_univ, Fintype.card_fin]
  let Z3 := (Finset.univ : Finset (Fin n)).filter (fun i => (3 * i.val) % n = 0)
  have hB0_Z3 : (B0Set n).card = Z3.card := by
    refine Finset.card_bij (fun t _ => t.1) ?_ ?_ ?_
    · intro ⟨x, y, z⟩ ht
      simp only [B0Set, Z3, AllSet, Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
      rcases ht with ⟨hsum, rfl, rfl⟩
      simpa only [show x.val + x.val + x.val = 3 * x.val by omega] using hsum
    · intro ⟨x₁, y₁, z₁⟩ h₁ ⟨x₂, y₂, z₂⟩ h₂ (hx : x₁ = x₂)
      simp only [B0Set, Finset.mem_filter] at h₁ h₂
      subst hx
      exact Prod.ext rfl (Prod.ext (h₁.2.1.symm.trans h₂.2.1)
        ((h₁.2.1.trans h₁.2.2).symm.trans (h₂.2.1.trans h₂.2.2)))
    · intro x hx
      simp only [Z3, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      refine ⟨(x, x, x), ?_, rfl⟩
      simp only [B0Set, AllSet, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨by simpa only [show x.val + x.val + x.val = 3 * x.val by omega] using hx, trivial⟩
  apply orchard_arith n (S3Set n).card hn
  · intro h3
    obtain ⟨m, hm⟩ := Nat.dvd_of_mod_eq_zero h3
    have hZ3_eq : Z3 = {⟨0, by omega⟩, ⟨m, by omega⟩, ⟨2 * m, by omega⟩} := by
      ext i
      simp only [Z3, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Fin.ext_iff]
      have hi : i.val < 3 * m := by rw [← hm]; exact i.isLt
      constructor
      · intro hmod
        obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero hmod
        have hq' : 3 * i.val = (3 * m) * q := by rw [← hm]; exact hq
        have hqlt : q < 3 := by nlinarith
        interval_cases q <;> omega
      · rintro (h | h | h) <;> rw [h, hm]
        · simp
        · exact Nat.mod_self _
        · rw [show 3 * (2 * m) = (3 * m) * 2 by ring, Nat.mul_mod_right]
    have hZ3_card : Z3.card = 3 := by
      rw [hZ3_eq, Finset.card_insert_of_notMem, Finset.card_pair]
      · simp [Fin.ext_iff]; omega
      · simp [Fin.ext_iff]; omega
    omega
  · intro h3
    have hZ3_eq : Z3 = {⟨0, by omega⟩} := by
      ext i
      simp only [Z3, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
      have hi : i.val < n := i.isLt
      constructor
      · intro hmod
        obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero hmod
        have hqlt : q < 3 := by nlinarith
        interval_cases q <;> omega
      · intro h; rw [h]; simp
    have hZ3_card : Z3.card = 1 := by rw [hZ3_eq, Finset.card_singleton]
    omega

private noncomputable def L3Set (P : Finset Plane) : Finset (Finset Plane) :=
  (P.powersetCard 3).filter fun (T : Finset Plane) =>
    Collinear ℝ (T : Set Plane) ∧
      ∀ p ∈ P, Collinear ℝ (insert p (T : Set Plane)) → p ∈ T

private lemma L3_card_eq_S3_card (n : ℕ) (hn0 : 0 < n) :
    let e : Fin n ↪ Plane := ⟨fun i => pt n i.val, pt_inj hn0⟩
    (L3Set (Finset.univ.map e)).card = (S3Set n).card := by
  intro e
  let P := Finset.univ.map e
  refine (Finset.card_bij (fun A _ => A.map e) ?_ ?_ ?_).symm
  · intro A hA
    simp only [S3Set, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hA
    obtain ⟨hAc, hAsum⟩ := hA
    obtain ⟨a, b, c, hab, hac, hbc, hAeq⟩ := Finset.card_eq_three.mp hAc
    subst hAeq
    have hsum_eq : (∑ x ∈ ({a, b, c} : Finset (Fin n)), x.val) = a.val + b.val + c.val := by
      rw [Finset.sum_insert, Finset.sum_pair hbc]
      · ring
      · simp [hab, hac]
    rw [hsum_eq] at hAsum
    have himg : ({a, b, c} : Finset (Fin n)).map e = {e a, e b, e c} := by
      rw [Finset.map_insert, Finset.map_insert, Finset.map_singleton]
    have himg_set : (({a, b, c} : Finset (Fin n)).map e : Set Plane) = {e a, e b, e c} := by
      rw [himg]; simp only [Finset.coe_insert, Finset.coe_singleton]
    have hcol : Collinear ℝ (({a, b, c} : Finset (Fin n)).map e : Set Plane) := by
      rw [himg_set]
      exact (collinear_pt_iff hn0 hab hbc hac.symm).mpr hAsum
    have hmax : ∀ p ∈ P, Collinear ℝ (insert p (({a, b, c} : Finset (Fin n)).map e : Set Plane)) →
        p ∈ ({a, b, c} : Finset (Fin n)).map e := by
      intro p hpP hcolp
      obtain ⟨l, _, rfl⟩ := Finset.mem_map.mp hpP
      by_contra hl
      have hla : l ≠ a := fun h => hl (by subst h; simp [himg])
      have hlb : l ≠ b := fun h => hl (by subst h; simp [himg])
      have hlc : l ≠ c := fun h => hl (by subst h; simp [himg])
      have hsub : ({pt n a.val, pt n b.val, pt n l.val} : Set Plane) ⊆
          insert (e l) (({a, b, c} : Finset (Fin n)).map e : Set Plane) := by
        rw [himg_set]
        intro x hx
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
        tauto
      have hcoll : Collinear ℝ ({pt n a.val, pt n b.val, pt n l.val} : Set Plane) :=
        hcolp.subset hsub
      have hsuml := (collinear_pt_iff hn0 hab hlb.symm hla).mp hcoll
      exact hlc (Fin.ext (unique_mod_partner l.isLt c.isLt hsuml hAsum))
    simp only [L3Set, Finset.mem_filter, Finset.mem_powersetCard]
    refine ⟨⟨?_, ?_⟩, hcol, hmax⟩
    · intro x hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx
      exact Finset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩
    · rw [Finset.card_map, hAc]
  · intro A₁ _ A₂ _ h
    exact Finset.map_injective e h
  · intro T hT
    simp only [L3Set, Finset.mem_filter, Finset.mem_powersetCard] at hT
    obtain ⟨⟨hTP, hTc⟩, hTcol, _⟩ := hT
    obtain ⟨p₁, p₂, p₃, h12, h13, h23, rfl⟩ := Finset.card_eq_three.mp hTc
    have hp1 : p₁ ∈ P := hTP (by simp)
    have hp2 : p₂ ∈ P := hTP (by simp)
    have hp3 : p₃ ∈ P := hTP (by simp)
    obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hp1
    obtain ⟨b, _, rfl⟩ := Finset.mem_map.mp hp2
    obtain ⟨c, _, rfl⟩ := Finset.mem_map.mp hp3
    have hab : a ≠ b := fun h => h12 (congrArg e h)
    have hac : a ≠ c := fun h => h13 (congrArg e h)
    have hbc : b ≠ c := fun h => h23 (congrArg e h)
    have hTcol' : Collinear ℝ ({pt n a.val, pt n b.val, pt n c.val} : Set Plane) := by
      change Collinear ℝ ({e a, e b, e c} : Set Plane)
      simpa only [Finset.coe_insert, Finset.coe_singleton] using hTcol
    have hsum := (collinear_pt_iff hn0 hab hbc hac.symm).mp hTcol'
    refine ⟨{a, b, c}, ?_, ?_⟩
    · simp only [S3Set, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
      refine ⟨?_, ?_⟩
      · rw [Finset.card_insert_of_notMem, Finset.card_pair hbc]
        simp [hab, hac]
      · rw [Finset.sum_insert, Finset.sum_pair hbc]
        · simpa only [add_assoc] using hsum
        · simp [hab, hac]
    · rw [Finset.map_insert, Finset.map_insert, Finset.map_singleton]

end OrchardBGS

theorem OMA.solution : OMA.R_wp_orchard_planting_problem_R2.H1 := by
  intro n hn
  have hn0 : 0 < n := by omega
  let e : Fin n ↪ Plane := ⟨fun i => OrchardBGS.pt n i.val, OrchardBGS.pt_inj hn0⟩
  let P : Finset Plane := Finset.univ.map e
  refine ⟨P, ?_, ?_⟩
  · simp [P, Finset.card_map]
  · have hlines : threePointLines P = (OrchardBGS.L3Set P).card := by
      have heq :
          {T : Finset Plane | T ⊆ P ∧ T.card = 3 ∧ Collinear ℝ (T : Set Plane) ∧
            ∀ p ∈ P, Collinear ℝ (insert p (T : Set Plane)) → p ∈ T} =
          (OrchardBGS.L3Set P : Set (Finset Plane)) := by
        ext T
        simp only [OrchardBGS.L3Set, Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard,
          Set.mem_ofPred_eq, and_assoc]
      rw [threePointLines, heq, Set.ncard_coe_finset]
    rw [hlines, OrchardBGS.L3_card_eq_S3_card n hn0, OrchardBGS.count_zero_triples n hn]
