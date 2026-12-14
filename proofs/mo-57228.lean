import OMAStatements.S_mo_57228

open OMA.S_mo_57228

private lemma lpNorm_eq_sum_rpow {n : ℕ} (p : ℝ) {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i) :
    lpNorm p x = (∑ i, x i ^ p) ^ (1 / p) := by
  simp only [lpNorm]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [abs_of_nonneg (hx i)]

private lemma lpNorm_nonneg {n : ℕ} (p : ℝ) (x : Fin n → ℝ) : 0 ≤ lpNorm p x :=
  Real.rpow_nonneg (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _) _

private lemma lpNorm_pos {n : ℕ} (hn : 1 ≤ n) {p : ℝ} {x : Fin n → ℝ}
    (hx : ∀ i, 0 < x i) : 0 < lpNorm p x := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
    ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  rw [lpNorm_eq_sum_rpow p fun i => (hx i).le]
  refine Real.rpow_pos_of_pos (Finset.sum_pos (fun i _ => Real.rpow_pos_of_pos (hx i) p) hne) _

private lemma lpNorm_rpow_p {n : ℕ} {p : ℝ} (hp : 0 < p) {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i) :
    lpNorm p x ^ p = ∑ i, x i ^ p := by
  rw [lpNorm_eq_sum_rpow p hx, ← Real.rpow_mul (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (hx i) p)]
  simp [hp.ne']

private lemma lpNorm_mono {n : ℕ} {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) {x : Fin n → ℝ}
    (hx : ∀ i, 0 ≤ x i) : lpNorm q x ≤ lpNorm p x := by
  have hq : 0 < q := lt_of_lt_of_le hp hpq
  have hcoord : ∀ i, x i ≤ lpNorm p x := fun i => by
    have hle : x i ^ p ≤ ∑ j, x j ^ p :=
      Finset.single_le_sum (fun j _ => Real.rpow_nonneg (hx j) p) (Finset.mem_univ i)
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (hx i) p) hle (by positivity : 0 ≤ 1 / p)
    rw [← Real.rpow_mul (hx i), mul_one_div_cancel hp.ne', Real.rpow_one] at hpow
    rwa [lpNorm_eq_sum_rpow p hx]
  have hsum : ∑ i, x i ^ q ≤ lpNorm p x ^ q := by
    have hterm : ∀ i, x i ^ q ≤ x i ^ p * lpNorm p x ^ (q - p) := fun i => by
      by_cases hxi : x i = 0
      · simp [hxi, hq.ne', hp.ne']
      · have hpos : 0 < x i := lt_of_le_of_ne (hx i) (Ne.symm hxi)
        have hqp : x i ^ q = x i ^ p * x i ^ (q - p) := by
          rw [← Real.rpow_add hpos, add_sub_cancel]
        rw [hqp]
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (hx i) (hcoord i) (sub_nonneg.mpr hpq))
          (Real.rpow_nonneg (hx i) p)
    calc ∑ i, x i ^ q ≤ ∑ i, x i ^ p * lpNorm p x ^ (q - p) := Finset.sum_le_sum fun i _ => hterm i
      _ = (∑ i, x i ^ p) * lpNorm p x ^ (q - p) := (Finset.sum_mul _ _ _).symm
      _ = lpNorm p x ^ p * lpNorm p x ^ (q - p) := by rw [lpNorm_rpow_p hp hx]
      _ = lpNorm p x ^ q := by
        by_cases hnp : lpNorm p x = 0
        · simp [hnp, hp.ne', hq.ne']
        · have hpos : 0 < lpNorm p x := lt_of_le_of_ne (lpNorm_nonneg p x) (Ne.symm hnp)
          rw [← Real.rpow_add hpos, add_sub_cancel]
  have hfin := Real.rpow_le_rpow (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (hx i) q)
    hsum (by positivity : 0 ≤ 1 / q)
  rw [← lpNorm_eq_sum_rpow q hx, ← Real.rpow_mul (lpNorm_nonneg p x), mul_one_div_cancel hq.ne',
    Real.rpow_one] at hfin
  exact hfin

private lemma lpNorm_holder_one_q {n : ℕ} {p q : ℝ} (hp : 1 < p) (hpq : p < q)
    {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i) (hx1 : ∑ i, x i = 1) :
    lpNorm p x ^ ((q - p) / (q * (p - 1))) ≤ lpNorm q x / lpNorm p x := by
  have hq : 1 < q := lt_trans hp hpq
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith
  let r : ℝ := (q - 1) / (q - p)
  let s : ℝ := (q - 1) / (p - 1)
  have hr : 1 < r := by
    rw [one_lt_div (by linarith)]
    linarith
  have hrs : r.HolderConjugate s := by
    rw [Real.holderConjugate_iff]
    refine ⟨hr, ?_⟩
    simp only [r, s]
    field_simp [show q - 1 ≠ 0 by linarith]
    ring
  have hhold := Real.inner_le_Lp_mul_Lq_of_nonneg (s := Finset.univ)
    (f := fun i : Fin n => x i ^ ((q - p) / (q - 1)))
    (g := fun i : Fin n => x i ^ (q * (p - 1) / (q - 1))) hrs
    (fun i _ => Real.rpow_nonneg (hx i) _) (fun i _ => Real.rpow_nonneg (hx i) _)
  have hlhs : ∑ i, x i ^ ((q - p) / (q - 1)) * x i ^ (q * (p - 1) / (q - 1)) =
      ∑ i, x i ^ p := by
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hxi : x i = 0
    · have hexp1 : (q - p) / (q - 1) ≠ 0 := div_ne_zero (by linarith) (by linarith)
      have hexp2 : q * (p - 1) / (q - 1) ≠ 0 := div_ne_zero (by nlinarith) (by linarith)
      simp [hxi, hexp1, hexp2, hp0.ne']
    · have hpos : 0 < x i := lt_of_le_of_ne (hx i) (Ne.symm hxi)
      rw [← Real.rpow_add hpos]
      congr 1
      field_simp [show q - 1 ≠ 0 by linarith]
      ring
  have hrhs1 : ∑ i, (x i ^ ((q - p) / (q - 1))) ^ r = 1 := by
    calc ∑ i, (x i ^ ((q - p) / (q - 1))) ^ r = ∑ i, x i := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Real.rpow_mul (hx i)]
          have : (q - p) / (q - 1) * r = 1 := by
            simp only [r]
            field_simp [show q - 1 ≠ 0 by linarith, show q - p ≠ 0 by linarith]
          rw [this, Real.rpow_one]
      _ = 1 := hx1
  have hrhs2 : ∑ i, (x i ^ (q * (p - 1) / (q - 1))) ^ s = lpNorm q x ^ q := by
    rw [lpNorm_rpow_p hq0 hx]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Real.rpow_mul (hx i)]
    have : q * (p - 1) / (q - 1) * s = q := by
      simp only [s]
      field_simp [show q - 1 ≠ 0 by linarith, show p - 1 ≠ 0 by linarith]
    rw [this]
  rw [hlhs, hrhs1, hrhs2, Real.one_rpow, one_mul, ← lpNorm_rpow_p hp0 hx] at hhold
  have hpos_p : 0 < lpNorm p x := by
    by_contra hle
    have hz : lpNorm p x = 0 := le_antisymm (not_lt.mp hle) (lpNorm_nonneg p x)
    have hq_le : lpNorm q x ≤ 0 := hz ▸ lpNorm_mono hp0 hpq.le hx
    have hq_z : lpNorm q x = 0 := le_antisymm hq_le (lpNorm_nonneg q x)
    have hsum1 : ∑ i, x i ^ p = 0 := by rw [← lpNorm_rpow_p hp0 hx, hz, Real.zero_rpow hp0.ne']
    have hzero : ∀ i ∈ (Finset.univ : Finset (Fin n)), x i = 0 := fun i hi => by
      have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => Real.rpow_nonneg (hx j) p)).mp hsum1 i hi
      by_contra hxi
      exact (Real.rpow_pos_of_pos (lt_of_le_of_ne (hx i) (Ne.symm hxi)) p).ne' hterm0
    have h10 : (1 : ℝ) = 0 := hx1 ▸ Finset.sum_eq_zero hzero
    norm_num at h10
  have h1s : 1 / s = (p - 1) / (q - 1) := by
    simp only [s, one_div_div]
  rw [h1s, ← Real.rpow_mul (lpNorm_nonneg q x)] at hhold
  have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (lpNorm_nonneg p x) p) hhold
    (by positivity : 0 ≤ (q - 1) / (q * (p - 1)))
  rw [← Real.rpow_mul (lpNorm_nonneg p x), ← Real.rpow_mul (lpNorm_nonneg q x)] at hpow
  have hexp_l : p * ((q - 1) / (q * (p - 1))) = 1 + (q - p) / (q * (p - 1)) := by
    field_simp [show q ≠ 0 by linarith, show p - 1 ≠ 0 by linarith]
    ring
  have hexp_r : q * ((p - 1) / (q - 1)) * ((q - 1) / (q * (p - 1))) = 1 := by
    field_simp [show q ≠ 0 by linarith, show p - 1 ≠ 0 by linarith, show q - 1 ≠ 0 by linarith]
  rw [hexp_l, hexp_r, Real.rpow_one, Real.rpow_add hpos_p, Real.rpow_one] at hpow
  exact (le_div_iff₀ hpos_p).mpr (by linarith)

private lemma lpNorm_ge_n_inv {n : ℕ} (hn : 1 ≤ n) {p : ℝ} (hp : 1 < p)
    {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i) (hx1 : ∑ i, x i = 1) :
    (n : ℝ) ^ (-(p - 1) / p) ≤ lpNorm p x := by
  let q' : ℝ := p / (p - 1)
  have hpq' : p.HolderConjugate q' := by
    rw [Real.holderConjugate_iff]
    refine ⟨hp, ?_⟩
    simp only [q']
    field_simp [show p - 1 ≠ 0 by linarith]
    ring
  have hhold := Real.inner_le_Lp_mul_Lq_of_nonneg (s := Finset.univ)
    (f := x) (g := fun _ => (1 : ℝ)) hpq' (fun i _ => hx i) (fun _ _ => zero_le_one)
  have hlhs : ∑ i, x i * (1 : ℝ) = 1 := by simpa using hx1
  have hrhs2 : (∑ _i : Fin n, (1 : ℝ) ^ q') ^ (1 / q') = (n : ℝ) ^ ((p - 1) / p) := by
    simp only [Real.one_rpow, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one, q',
      one_div_div]
  rw [hlhs, hrhs2, ← lpNorm_eq_sum_rpow p hx] at hhold
  have hn0 : (0 : ℝ) < n := by positivity
  have hn_pos : 0 < (n : ℝ) ^ ((p - 1) / p) := Real.rpow_pos_of_pos hn0 _
  have hdiv : ((n : ℝ) ^ ((p - 1) / p))⁻¹ ≤ lpNorm p x := by
    rw [inv_le_iff_one_le_mul₀ hn_pos]
    linarith [mul_comm (lpNorm p x) ((n : ℝ) ^ ((p - 1) / p))]
  rw [← Real.rpow_neg hn0.le] at hdiv
  convert hdiv using 2
  ring

private lemma linfNorm_ge_one {n : ℕ} (hn : 1 ≤ n) {y z : Fin n → ℝ}
    (hy : ValidVec y) (hz : ValidVec z) : 1 ≤ linfNorm (coordDiv z y) := by
  have hle : ∃ i : Fin n, y i ≤ z i := by
    by_contra hlt
    push Not at hlt
    have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    have hsum := Finset.sum_lt_sum_of_nonempty hne fun i _ => hlt i
    rw [hz.2, hy.2] at hsum
    exact lt_irrefl 1 hsum
  obtain ⟨i, hi⟩ := hle
  have hdiv : 1 ≤ |coordDiv z y i| := by
    rw [coordDiv, abs_of_nonneg (div_nonneg (hz.1 i).1.le (hy.1 i).1.le),
      one_le_div (hy.1 i).1]
    exact hi
  exact le_trans hdiv (le_ciSup (Finite.bddAbove_range (fun j => |coordDiv z y j|)) i)

private lemma lpNorm_le_linf_mul {n : ℕ} {q : ℝ} (hq : 0 < q) {y z : Fin n → ℝ}
    (hy : ValidVec y) (hz : ValidVec z) :
    lpNorm q z ≤ linfNorm (coordDiv z y) * lpNorm q y := by
  let M : ℝ := linfNorm (coordDiv z y)
  have hM0 : 0 ≤ M := by
    by_cases hn : n = 0
    · subst hn
      simp [M, linfNorm]
    · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn
      exact le_trans (abs_nonneg _)
        (le_ciSup (Finite.bddAbove_range (fun j => |coordDiv z y j|)) (⟨0, hn1⟩ : Fin n))
  have hcoord : ∀ i, z i ≤ M * y i := fun i => by
    have h1 : |coordDiv z y i| ≤ M :=
      le_ciSup (Finite.bddAbove_range (fun j => |coordDiv z y j|)) i
    rw [coordDiv, abs_of_nonneg (div_nonneg (hz.1 i).1.le (hy.1 i).1.le),
      div_le_iff₀ (hy.1 i).1] at h1
    exact h1
  have hsum : ∑ i, z i ^ q ≤ M ^ q * ∑ i, y i ^ q := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← Real.mul_rpow hM0 (hy.1 i).1.le]
    exact Real.rpow_le_rpow (hz.1 i).1.le (hcoord i) hq.le
  have hpow := Real.rpow_le_rpow (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (hz.1 i).1.le q)
    hsum (by positivity : 0 ≤ 1 / q)
  rw [← lpNorm_eq_sum_rpow q fun i => (hz.1 i).1.le,
    Real.mul_rpow (Real.rpow_nonneg hM0 q) (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (hy.1 i).1.le q),
    ← lpNorm_eq_sum_rpow q fun i => (hy.1 i).1.le,
    ← Real.rpow_mul hM0, mul_one_div_cancel hq.ne', Real.rpow_one] at hpow
  exact hpow

private lemma sum_three_blocks {n m : ℕ} (hn : 1 ≤ n) (hm : m ≤ n - 1) (a b c : ℝ) :
    ∑ i : Fin n, (if i.1 = 0 then a else if i.1 ≤ m then b else c) =
      a + (m : ℝ) * b + ((n - 1 - m : ℕ) : ℝ) * c := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hn)
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, ↓reduceIte, Fin.val_succ, Nat.succ_ne_zero]
  have htail : (∑ i : Fin k, if i.1 + 1 ≤ m then b else c) =
      (m : ℝ) * b + ((k - m : ℕ) : ℝ) * c := by
    rw [Fin.sum_univ_eq_sum_range (fun i => if i + 1 ≤ m then b else c)]
    have hkm : k = m + (k - m) := by omega
    conv_lhs => rw [hkm, Finset.sum_range_add]
    have h1 : ∑ i ∈ Finset.range m, (if i + 1 ≤ m then b else c) = (m : ℝ) * b := by
      have : ∑ i ∈ Finset.range m, (if i + 1 ≤ m then b else c) = ∑ _i ∈ Finset.range m, b := by
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [Finset.mem_range] at hi
        simp [hi]
      rw [this, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have h2 : ∑ i ∈ Finset.range (k - m), (if m + i + 1 ≤ m then b else c) =
        ((k - m : ℕ) : ℝ) * c := by
      have : ∑ i ∈ Finset.range (k - m), (if m + i + 1 ≤ m then b else c) =
          ∑ _i ∈ Finset.range (k - m), c := by
        refine Finset.sum_congr rfl fun i _ => ?_
        have : ¬ (m + i + 1 ≤ m) := by omega
        simp [this]
      rw [this, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [h1, h2]
  rw [htail]
  simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero, add_assoc]

private lemma validVec_of_pos {n : ℕ} (hn : 2 ≤ n) {x : Fin n → ℝ} (hpos : ∀ i, 0 < x i)
    (hsum : ∑ i, x i = 1) : ValidVec x := by
  refine ⟨fun i => ⟨hpos i, ?_⟩, hsum⟩
  let j : Fin n := if i.1 = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
  have hj : j ≠ i := fun h => by
    have hv := congrArg Fin.val h
    dsimp [j] at hv
    split_ifs at hv with h0
    · rw [h0] at hv; norm_num at hv
    · exact h0 hv.symm
  have hle : x i + x j ≤ ∑ k, x k :=
    Finset.add_le_sum (fun k _ => (hpos k).le) (Finset.mem_univ i) (Finset.mem_univ j) hj.symm
  linarith [hpos j, hsum]

private lemma mul_div_rpow {m t : ℝ} (hm : 0 < m) (ht : t ≠ 1) :
    m * ((1 / 3 : ℝ) / m) ^ t = (1 / 3 : ℝ) ^ t * m ^ (1 - t) := by
  rw [Real.div_rpow (by norm_num) hm.le]
  have hmp : m ^ (1 - t) = m * (m ^ t)⁻¹ := by
    rw [← Real.rpow_neg hm.le, ← Real.rpow_one_add' hm.le]
    · ring_nf
    · intro h; exact ht (by linarith only [h])
  rw [hmp]; ring

private lemma rc_le_inv {a r rc : ℝ} (ha : 0 < a) (hr : 0 < r)
    (hrc : rc = (1 - a - 1 / 3) / r) : rc ≤ r⁻¹ := by
  rw [hrc, ← one_div]
  exact div_le_div_of_nonneg_right (by linarith) hr.le

private lemma mul_rc_pow_le {r rc t : ℝ} (hr : 0 < r) (hrc0 : 0 ≤ rc) (hrc : rc ≤ r⁻¹)
    (ht : 0 < t) (ht1 : t ≠ 1) : r * rc ^ t ≤ r ^ (1 - t) := by
  have hrcp : rc ^ t ≤ r ^ (-t) := by
    rw [show r ^ (-t) = (r⁻¹) ^ t by rw [← Real.rpow_neg_one, ← Real.rpow_mul hr.le]; ring_nf]
    exact Real.rpow_le_rpow hrc0 hrc ht.le
  calc r * rc ^ t ≤ r * r ^ (-t) := mul_le_mul_of_nonneg_left hrcp hr.le
    _ = r ^ (1 - t) := by
      rw [← Real.rpow_one_add' hr.le (by intro h; exact ht1 (by linarith only [h]))]
      ring_nf

private lemma div_three_rpow {n t : ℝ} (hn : 0 ≤ n) :
    (n / 3) ^ (1 - t) = 3 ^ (t - 1) * n ^ (1 - t) := by
  rw [Real.div_rpow hn (by norm_num), div_eq_mul_inv, ← Real.rpow_neg (by norm_num)]
  ring_nf

private lemma rc_pow_bound {r rc n t : ℝ} (hr : 0 < r) (hrc0 : 0 ≤ rc) (hrc : rc ≤ r⁻¹)
    (hn : 0 < n) (hrn : n / 3 ≤ r) (ht : 1 < t) :
    r * rc ^ t ≤ 3 ^ (t - 1) * n ^ (1 - t) := by
  refine (mul_rc_pow_le hr hrc0 hrc (lt_trans zero_lt_one ht) (ne_of_gt ht)).trans ?_
  calc r ^ (1 - t) ≤ (n / 3) ^ (1 - t) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hrn (sub_nonpos.mpr ht.le)
    _ = 3 ^ (t - 1) * n ^ (1 - t) := div_three_rpow hn.le

private lemma sum3rpow {n m : ℕ} (hn : 1 ≤ n) (hm : m ≤ n - 1) (a b c t : ℝ) :
    ∑ i : Fin n, (if i.1 = 0 then a else if i.1 ≤ m then b else c) ^ t =
      a ^ t + (m : ℝ) * b ^ t + ((n - 1 - m : ℕ) : ℝ) * c ^ t := by
  rw [← sum_three_blocks hn hm (a ^ t) (b ^ t) (c ^ t)]
  exact Finset.sum_congr rfl fun i _ => by split_ifs <;> rfl

theorem OMA.solution : type_of% @OMA.S_mo_57228.main := by
  intro p q hp hpq
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith
  have hq1 : 1 < q := by linarith
  let α : ℝ := (p - 1) * (q - p) / (p ^ 2 * (q - 1))
  have hα_pos : 0 < α := by
    simp only [α]
    positivity
  constructor
  · intro n hn y z hy hz
    have hn1 : 1 ≤ n := by omega
    have hy_pos : ∀ i, 0 ≤ y i := fun i => (hy.1 i).1.le
    have hz_pos : ∀ i, 0 ≤ z i := fun i => (hz.1 i).1.le
    have hyp_pos : 0 < lpNorm p y := lpNorm_pos hn1 fun i => (hy.1 i).1
    have hyq_pos : 0 < lpNorm q y := lpNorm_pos hn1 fun i => (hy.1 i).1
    have hzp_pos : 0 < lpNorm p z := lpNorm_pos hn1 fun i => (hz.1 i).1
    let M : ℝ := linfNorm (coordDiv z y)
    have hM1 : 1 ≤ M := linfNorm_ge_one hn1 hy hz
    have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM1
    let den : ℝ := M * (lpNorm q y / lpNorm p y)
    have hden_pos : 0 < den := mul_pos hM_pos (div_pos hyq_pos hyp_pos)
    let R : ℝ := (lpNorm q z / lpNorm p z) / den
    have hR_nonneg : 0 ≤ R := div_nonneg (div_nonneg (lpNorm_nonneg q z) hzp_pos.le) hden_pos.le
    let β : ℝ := (q - p) / (q * (p - 1))
    have hβ_pos : 0 < β := by
      simp only [β]
      positivity
    have hR_bd1 : R ≤ lpNorm p y ^ (-β) := by
      have hz_ratio : lpNorm q z / lpNorm p z ≤ 1 :=
        (div_le_one hzp_pos).mpr (lpNorm_mono hp0 hpq.le hz_pos)
      have hy_hold : lpNorm p y ^ β ≤ lpNorm q y / lpNorm p y :=
        lpNorm_holder_one_q hp hpq hy_pos hy.2
      have hden_ge : lpNorm p y ^ β ≤ den := by
        calc lpNorm p y ^ β = 1 * lpNorm p y ^ β := (one_mul _).symm
          _ ≤ M * (lpNorm q y / lpNorm p y) := mul_le_mul hM1 hy_hold (Real.rpow_nonneg hyp_pos.le _) hM_pos.le
      have hden_ge' : 0 < lpNorm p y ^ β := Real.rpow_pos_of_pos hyp_pos β
      calc R = (lpNorm q z / lpNorm p z) / den := rfl
        _ ≤ 1 / lpNorm p y ^ β := div_le_div₀ zero_le_one hz_ratio hden_ge' hden_ge
        _ = lpNorm p y ^ (-β) := by rw [one_div, Real.rpow_neg hyp_pos.le]
    have hR_bd2 : R ≤ (n : ℝ) ^ ((p - 1) / p) * lpNorm p y := by
      have hzq_le : lpNorm q z ≤ M * lpNorm q y := lpNorm_le_linf_mul hq0 hy hz
      have hzp_ge : (n : ℝ) ^ (-(p - 1) / p) ≤ lpNorm p z := lpNorm_ge_n_inv hn1 hp hz_pos hz.2
      have hn_pos : (0 : ℝ) < n := by positivity
      have hzp_inv : (lpNorm p z)⁻¹ ≤ (n : ℝ) ^ ((p - 1) / p) := by
        calc (lpNorm p z)⁻¹ ≤ ((n : ℝ) ^ (-(p - 1) / p))⁻¹ :=
              inv_anti₀ (Real.rpow_pos_of_pos hn_pos _) hzp_ge
          _ = (n : ℝ) ^ (-(-(p - 1) / p)) := (Real.rpow_neg hn_pos.le _).symm
          _ = (n : ℝ) ^ ((p - 1) / p) := by ring_nf
      have hnum : lpNorm q z / lpNorm p z ≤ M * lpNorm q y * (n : ℝ) ^ ((p - 1) / p) := by
        rw [div_eq_mul_inv]
        exact mul_le_mul hzq_le hzp_inv (inv_nonneg.mpr hzp_pos.le) (mul_nonneg hM_pos.le hyq_pos.le)
      calc R = (lpNorm q z / lpNorm p z) / (M * (lpNorm q y / lpNorm p y)) := rfl
        _ ≤ (M * lpNorm q y * (n : ℝ) ^ ((p - 1) / p)) / (M * (lpNorm q y / lpNorm p y)) :=
          div_le_div_of_nonneg_right hnum hden_pos.le
        _ = (n : ℝ) ^ ((p - 1) / p) * lpNorm p y := by
          field_simp [hM_pos.ne', hyq_pos.ne', hyp_pos.ne']
    have hcomb : R ^ (1 + β) ≤ ((n : ℝ) ^ ((p - 1) / p)) ^ β := by
      have h1 : R ^ (1 : ℝ) ≤ lpNorm p y ^ (-β) := by simpa using hR_bd1
      have h2 : R ^ β ≤ ((n : ℝ) ^ ((p - 1) / p) * lpNorm p y) ^ β :=
        Real.rpow_le_rpow hR_nonneg hR_bd2 hβ_pos.le
      rw [Real.mul_rpow (Real.rpow_nonneg (by positivity) _) hyp_pos.le] at h2
      calc R ^ (1 + β) = R ^ (1 : ℝ) * R ^ β := Real.rpow_add' hR_nonneg (by positivity)
        _ ≤ lpNorm p y ^ (-β) * (((n : ℝ) ^ ((p - 1) / p)) ^ β * lpNorm p y ^ β) :=
          mul_le_mul h1 h2 (Real.rpow_nonneg hR_nonneg β) (Real.rpow_nonneg hyp_pos.le _)
        _ = ((n : ℝ) ^ ((p - 1) / p)) ^ β * (lpNorm p y ^ (-β) * lpNorm p y ^ β) := by ring
        _ = ((n : ℝ) ^ ((p - 1) / p)) ^ β := by
          rw [← Real.rpow_add hyp_pos, neg_add_cancel, Real.rpow_zero, mul_one]
    have hR_le : R ≤ (n : ℝ) ^ α := by
      have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hR_nonneg _) hcomb
        (by positivity : 0 ≤ 1 / (1 + β))
      rw [← Real.rpow_mul hR_nonneg, mul_one_div_cancel (by positivity : 1 + β ≠ 0), Real.rpow_one,
        ← Real.rpow_mul (Real.rpow_nonneg (by positivity) _),
        ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ n)] at hpow
      have h1β : 1 + β = p * (q - 1) / (q * (p - 1)) := by
        simp only [β]
        field_simp [show q ≠ 0 by linarith, show p - 1 ≠ 0 by linarith]
        ring
      have hexp : (p - 1) / p * (β * (1 / (1 + β))) = α := by
        rw [h1β]
        simp only [β, α]
        field_simp [show p ≠ 0 by linarith, show q ≠ 0 by linarith, show p - 1 ≠ 0 by linarith,
          show q - 1 ≠ 0 by linarith]
      rw [hexp] at hpow
      exact hpow
    simpa only [den, M, mul_assoc] using (div_le_iff₀ hden_pos).mp hR_le
  · let γ : ℝ := q * (p - 1) / (p * (q - 1))
    have hγ_pos : 0 < γ := by
      simp only [γ]
      positivity
    have hγ_lt_one : γ < 1 := by
      simp only [γ]
      rw [div_lt_one (by positivity)]
      nlinarith
    have h1mγ : 0 < 1 - γ := sub_pos.mpr hγ_lt_one
    have htend : Filter.Tendsto (fun x : ℝ => x ^ (1 - γ)) Filter.atTop Filter.atTop :=
      tendsto_rpow_atTop h1mγ
    rw [Filter.tendsto_atTop_atTop] at htend
    obtain ⟨B, hB⟩ := htend 2
    let N₀ : ℕ := max 6 (Nat.ceil (max B 1))
    have hN₀_ge6 : 6 ≤ N₀ := le_max_left _ _
    let c₁ : ℝ := (1 / 3 : ℝ) / (2 + 3 ^ (p - 1)) ^ (1 / p)
    have hc₁_pos : 0 < c₁ := by positivity
    let C₂ : ℝ := (1 / 3 : ℝ) ^ q + (1 / 3 : ℝ) ^ q * 2 ^ (q - 1) + 3 ^ (q - 1)
    have hC₂_pos : 0 < C₂ := by positivity
    let c : ℝ := min (c₁ / (3 * (3 * C₂ ^ (1 / q)))) ((N₀ : ℝ) ^ (-α))
    have hc_pos : 0 < c := lt_min (by positivity) (Real.rpow_pos_of_pos (by positivity) _)
    refine ⟨c, hc_pos, fun n hn => ?_⟩
    by_cases hn_big : N₀ ≤ n
    · have hn6 : 6 ≤ n := le_trans hN₀_ge6 hn_big
      have hn1 : 1 ≤ n := by omega
      have hn_ge_B : B ≤ (n : ℝ) := by
        have h1 : Nat.ceil (max B 1) ≤ N₀ := le_max_right _ _
        exact (le_max_left B 1).trans ((Nat.le_ceil _).trans (Nat.cast_le.mpr (h1.trans hn_big)))
      have hn_pow_ge2 : 2 ≤ (n : ℝ) ^ (1 - γ) := hB (n : ℝ) hn_ge_B
      have hn_rpow_half : (n : ℝ) ^ γ ≤ (n : ℝ) / 2 := by
        have hpos_n : (0 : ℝ) < n := by positivity
        have hmul : (n : ℝ) ^ γ * 2 ≤ (n : ℝ) ^ γ * (n : ℝ) ^ (1 - γ) :=
          mul_le_mul_of_nonneg_left hn_pow_ge2 (Real.rpow_nonneg hpos_n.le γ)
        rw [← Real.rpow_add hpos_n, add_sub_cancel, Real.rpow_one] at hmul
        linarith
      let m : ℕ := Nat.floor ((n : ℝ) ^ γ)
      have hm_ge1 : 1 ≤ m := by
        rw [Nat.one_le_floor_iff]
        exact Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ n)) hγ_pos.le
      have hm_le_half : (m : ℝ) ≤ (n : ℝ) / 2 := (Nat.floor_le (by positivity)).trans hn_rpow_half
      have hm_le_n2 : m ≤ n / 2 := by
        have h1 : (m : ℝ) ≤ (n : ℝ) / 2 := hm_le_half
        have : m * 2 ≤ n := by
          have : (m : ℝ) * 2 ≤ (n : ℝ) := by linarith
          exact_mod_cast this
        omega
      let r : ℕ := n - 1 - m
      have hr_ge_n3 : (n : ℝ) / 3 ≤ (r : ℝ) := by
        have h6 : 6 ≤ n := hn6
        have hm' : m ≤ n / 2 := hm_le_n2
        have hnat : n ≤ 3 * r := by omega
        have : (n : ℝ) ≤ 3 * (r : ℝ) := by exact_mod_cast hnat
        linarith
      have hr_pos : 0 < r := by omega
      have hm_le_n1 : m ≤ n - 1 := by omega
      let a : ℝ := (n : ℝ) ^ (-(p - 1) / p) / 3
      let b : ℝ := (1 / 3 : ℝ) / (m : ℝ)
      let rc : ℝ := (1 - a - 1 / 3) / (r : ℝ)
      have ha_pos : 0 < a := by positivity
      have ha_le : a ≤ 1 / 3 := by
        have : (n : ℝ) ^ (-(p - 1) / p) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast (by omega : 1 ≤ n))
            (div_nonpos_of_nonpos_of_nonneg (by linarith) hp0.le)
        simp only [a]
        linarith
      have hb_pos : 0 < b := by positivity
      have hrc_num_ge : 1 / 3 ≤ 1 - a - 1 / 3 := by linarith
      have hrc_num_le : 1 - a - 1 / 3 ≤ 2 / 3 := by linarith
      have hrc_pos : 0 < rc := div_pos (by linarith) (by positivity)
      let y : Fin n → ℝ := fun i => if i.1 = 0 then a else if i.1 ≤ m then b else rc
      let eps : ℝ := (n : ℝ)⁻¹
      have heps_pos : 0 < eps := by positivity
      have heps_le : eps ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hn1)
      let w : Fin n → ℝ := fun i => if i.1 = 0 then a else if i.1 ≤ m then eps * b else rc
      have hy_pos : ∀ i, 0 < y i := fun i => by
        dsimp only [y]
        split_ifs <;> assumption
      have hw_pos : ∀ i, 0 < w i := fun i => by
        dsimp only [w]
        split_ifs <;> positivity
      have hy_sum : ∑ i, y i = 1 := by
        dsimp only [y]
        rw [sum_three_blocks hn1 hm_le_n1 a b rc]
        have hm0 : (m : ℝ) ≠ 0 := by positivity
        have hr0 : (r : ℝ) ≠ 0 := by positivity
        simp only [b, rc]
        field_simp [hm0, hr0]
        ring
      have hy_valid : ValidVec y := validVec_of_pos hn hy_pos hy_sum
      let S : ℝ := ∑ i, w i
      have hS_ge : 1 / 3 ≤ S := by
        have hw_sum : S = a + (m : ℝ) * (eps * b) + (r : ℝ) * rc :=
          sum_three_blocks hn1 hm_le_n1 a (eps * b) rc
        have hr0 : (r : ℝ) ≠ 0 := by positivity
        have hrc_mul : (r : ℝ) * rc = 1 - a - 1 / 3 := by
          simp only [rc]
          field_simp [hr0]
        rw [hw_sum, hrc_mul]
        have : 0 ≤ (m : ℝ) * (eps * b) := by positivity
        linarith
      have hS_pos : 0 < S := lt_of_lt_of_le (by norm_num) hS_ge
      let z : Fin n → ℝ := fun i => w i / S
      have hz_pos : ∀ i, 0 < z i := fun i => div_pos (hw_pos i) hS_pos
      have hz_sum : ∑ i, z i = 1 := by
        simp only [z, ← Finset.sum_div]
        exact div_self hS_pos.ne'
      have hz_valid : ValidVec z := validVec_of_pos hn hz_pos hz_sum
      have hne_fin : Nonempty (Fin n) := ⟨⟨0, hn1⟩⟩
      have hM_le3 : linfNorm (coordDiv z y) ≤ 3 := by
        refine ciSup_le fun i => ?_
        rw [coordDiv, abs_of_nonneg (div_nonneg (hz_pos i).le (hy_pos i).le),
          div_le_iff₀ (hy_pos i)]
        have hwi : w i ≤ y i := by
          dsimp only [w, y]
          split_ifs
          · exact le_rfl
          · exact mul_le_of_le_one_left hb_pos.le heps_le
          · exact le_rfl
        calc z i = w i / S := rfl
          _ ≤ y i / (1 / 3) := div_le_div₀ (hy_pos i).le hwi (by norm_num) hS_ge
          _ = 3 * y i := by ring
      have hw_eq_z : lpNorm q z / lpNorm p z = lpNorm q w / lpNorm p w := by
        have hscale : ∀ t : ℝ, 0 < t → lpNorm t z = lpNorm t w / S := fun t ht => by
          rw [lpNorm_eq_sum_rpow t fun i => (hz_pos i).le,
            lpNorm_eq_sum_rpow t fun i => (hw_pos i).le]
          have hsum_z : ∑ i, z i ^ t = (∑ i, w i ^ t) / S ^ t := by
            simp only [z, Finset.sum_div]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Real.div_rpow (hw_pos i).le hS_pos.le]
          rw [hsum_z, Real.div_rpow (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (hw_pos i).le t)
            (Real.rpow_nonneg hS_pos.le t), ← Real.rpow_mul hS_pos.le,
            mul_one_div_cancel ht.ne', Real.rpow_one]
        rw [hscale q hq0, hscale p hp0]
        field_simp [hS_pos.ne']
      have hwq_ge : (1 / 3 : ℝ) * (n : ℝ) ^ (-(p - 1) / p) ≤ lpNorm q w := by
        have hterm : (a ^ q) ≤ ∑ i, w i ^ q := by
          rw [← show w ⟨0, hn1⟩ = a by simp [w]]
          exact Finset.single_le_sum (fun i _ => Real.rpow_nonneg (hw_pos i).le q) (Finset.mem_univ _)
        have hpow := Real.rpow_le_rpow (Real.rpow_nonneg ha_pos.le q) hterm (by positivity : 0 ≤ 1 / q)
        rw [← Real.rpow_mul ha_pos.le, mul_one_div_cancel hq0.ne', Real.rpow_one,
          ← lpNorm_eq_sum_rpow q fun i => (hw_pos i).le] at hpow
        simpa [a, div_eq_mul_inv, mul_comm] using hpow
      have hwp_le : lpNorm p w ≤ (2 + 3 ^ (p - 1)) ^ (1 / p) * (n : ℝ) ^ (-(p - 1) / p) := by
        have hsum_w : ∑ i, w i ^ p = a ^ p + (m : ℝ) * (eps * b) ^ p + (r : ℝ) * rc ^ p := by
          dsimp only [w]
          exact sum3rpow hn1 hm_le_n1 a (eps * b) rc p
        have h1 : a ^ p ≤ (n : ℝ) ^ (1 - p) := by
          have ha_le1 : a ≤ (n : ℝ) ^ (-(p - 1) / p) :=
            div_le_self (by positivity) (by norm_num)
          have hpow := Real.rpow_le_rpow ha_pos.le ha_le1 hp0.le
          rw [← Real.rpow_mul (by positivity : (0 : ℝ) ≤ n)] at hpow
          have hexp : -(p - 1) / p * p = 1 - p := by
            field_simp [hp0.ne']
            ring
          rwa [hexp] at hpow
        have h2 : (m : ℝ) * (eps * b) ^ p ≤ (n : ℝ) ^ (1 - p) := by
          have hmb : (m : ℝ) * (eps * b) ^ p = eps ^ p * (1 / 3 : ℝ) ^ p * (m : ℝ) ^ (1 - p) := by
            rw [Real.mul_rpow heps_pos.le hb_pos.le, ← mul_assoc,
              mul_comm (m : ℝ) (eps ^ p), mul_assoc]
            simp only [b]
            rw [mul_div_rpow (by positivity) (ne_of_gt hp)]
            ring
          rw [hmb]
          have hm_le1 : (m : ℝ) ^ (1 - p) ≤ 1 :=
            Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hm_ge1) (by linarith)
          have h3_le1 : (1 / 3 : ℝ) ^ p ≤ 1 := Real.rpow_le_one (by norm_num) (by norm_num) hp0.le
          have heps_p : eps ^ p ≤ (n : ℝ) ^ (1 - p) := by
            have hnp : (0 : ℝ) < n := by positivity
            rw [show eps = (n : ℝ) ^ (-1 : ℝ) by simp [eps, Real.rpow_neg_one],
              ← Real.rpow_mul hnp.le]
            exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1) (by linarith)
          calc eps ^ p * (1 / 3 : ℝ) ^ p * (m : ℝ) ^ (1 - p)
              ≤ (n : ℝ) ^ (1 - p) * 1 * 1 := by
                gcongr
            _ = (n : ℝ) ^ (1 - p) := by ring
        have h3 : (r : ℝ) * rc ^ p ≤ 3 ^ (p - 1) * (n : ℝ) ^ (1 - p) :=
          rc_pow_bound (by positivity) hrc_pos.le (rc_le_inv ha_pos (by positivity) (by simp only [rc]))
            (by positivity) hr_ge_n3 hp
        have htot : ∑ i, w i ^ p ≤ (2 + 3 ^ (p - 1)) * (n : ℝ) ^ (1 - p) := by
          rw [hsum_w]
          linarith
        have hpow := Real.rpow_le_rpow (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (hw_pos i).le p)
          htot (by positivity : 0 ≤ 1 / p)
        rw [← lpNorm_eq_sum_rpow p fun i => (hw_pos i).le,
          Real.mul_rpow (by positivity) (Real.rpow_nonneg (by positivity) _),
          ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ n)] at hpow
        have hexp : (1 - p) * (1 / p) = -(p - 1) / p := by
          field_simp [hp0.ne']
          ring
        rwa [hexp] at hpow
      have hzp_pos : 0 < lpNorm p w := lpNorm_pos hn1 hw_pos
      have hz_ratio_ge : c₁ ≤ lpNorm q z / lpNorm p z := by
        rw [hw_eq_z]
        have hwp_max_pos : 0 < (2 + 3 ^ (p - 1)) ^ (1 / p) * (n : ℝ) ^ (-(p - 1) / p) := by positivity
        calc c₁ = ((1 / 3 : ℝ) * (n : ℝ) ^ (-(p - 1) / p)) /
                ((2 + 3 ^ (p - 1)) ^ (1 / p) * (n : ℝ) ^ (-(p - 1) / p)) := by
              simp only [c₁]
              field_simp [show (n : ℝ) ^ (-(p - 1) / p) ≠ 0 by positivity]
          _ ≤ lpNorm q w / lpNorm p w :=
            div_le_div₀ (lpNorm_nonneg q w) hwq_ge hzp_pos hwp_le
      have hyp_ge : (1 / 3 : ℝ) * (n : ℝ) ^ (-γ * (p - 1) / p) ≤ lpNorm p y := by
        have hterm : (m : ℝ) * b ^ p ≤ ∑ i, y i ^ p := by
          have hsum_y : ∑ i, y i ^ p = a ^ p + (m : ℝ) * b ^ p + (r : ℝ) * rc ^ p := by
            dsimp only [y]
            exact sum3rpow hn1 hm_le_n1 a b rc p
          rw [hsum_y]
          have h1 : 0 ≤ a ^ p := by positivity
          have h2 : 0 ≤ (r : ℝ) * rc ^ p := by positivity
          linarith
        have hm_pow : (n : ℝ) ^ (-γ * (p - 1)) ≤ (m : ℝ) ^ (1 - p) := by
          have hm_le_ng : (m : ℝ) ≤ (n : ℝ) ^ γ := Nat.floor_le (by positivity)
          have hpos_m : (0 : ℝ) < m := by positivity
          have h1 := Real.rpow_le_rpow_of_nonpos hpos_m hm_le_ng (by linarith : 1 - p ≤ 0)
          rw [← Real.rpow_mul (by positivity : (0 : ℝ) ≤ n)] at h1
          convert h1 using 2
          ring
        have hmb_eq : (m : ℝ) * b ^ p = (1 / 3 : ℝ) ^ p * (m : ℝ) ^ (1 - p) := by
          simp only [b]
          exact mul_div_rpow (by positivity) (ne_of_gt hp)
        have hge : (1 / 3 : ℝ) ^ p * (n : ℝ) ^ (-γ * (p - 1)) ≤ ∑ i, y i ^ p := by
          calc (1 / 3 : ℝ) ^ p * (n : ℝ) ^ (-γ * (p - 1))
              ≤ (1 / 3 : ℝ) ^ p * (m : ℝ) ^ (1 - p) := mul_le_mul_of_nonneg_left hm_pow (by positivity)
            _ = (m : ℝ) * b ^ p := hmb_eq.symm
            _ ≤ ∑ i, y i ^ p := hterm
        have hpow := Real.rpow_le_rpow (by positivity) hge (by positivity : 0 ≤ 1 / p)
        rw [← lpNorm_eq_sum_rpow p fun i => (hy_pos i).le,
          Real.mul_rpow (by positivity) (Real.rpow_nonneg (by positivity) _),
          ← Real.rpow_mul (by norm_num), mul_one_div_cancel hp0.ne', Real.rpow_one,
          ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ n)] at hpow
        have hexp : -γ * (p - 1) * (1 / p) = -γ * (p - 1) / p := by ring
        rwa [hexp] at hpow
      have hyq_le : lpNorm q y ≤ C₂ ^ (1 / q) * (n : ℝ) ^ (-(p - 1) / p) := by
        have hsum_y : ∑ i, y i ^ q = a ^ q + (m : ℝ) * b ^ q + (r : ℝ) * rc ^ q := by
          dsimp only [y]
          exact sum3rpow hn1 hm_le_n1 a b rc q
        have h1 : a ^ q = (1 / 3 : ℝ) ^ q * (n : ℝ) ^ (-q * (p - 1) / p) := by
          simp only [a]
          rw [Real.div_rpow (Real.rpow_nonneg (by positivity) _) (by norm_num),
            ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ n), div_eq_mul_inv, one_div,
            Real.inv_rpow (by norm_num), mul_comm _ ((3 ^ q : ℝ)⁻¹)]
          congr 2
          ring
        have h2 : (m : ℝ) * b ^ q ≤ (1 / 3 : ℝ) ^ q * 2 ^ (q - 1) * (n : ℝ) ^ (-q * (p - 1) / p) := by
          have hmb_eq : (m : ℝ) * b ^ q = (1 / 3 : ℝ) ^ q * (m : ℝ) ^ (1 - q) := by
            simp only [b]
            exact mul_div_rpow (by positivity) (ne_of_gt hq1)
          have hm_ge_half : (n : ℝ) ^ γ / 2 ≤ (m : ℝ) := by
            have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge1
            have hm_gt : (n : ℝ) ^ γ - 1 < (m : ℝ) := Nat.sub_one_lt_floor _
            by_cases hng2 : 2 ≤ (n : ℝ) ^ γ
            · linarith only [hng2, hm_gt]
            · linarith only [hng2, hm1]
          have hm_pow : (m : ℝ) ^ (1 - q) ≤ 2 ^ (q - 1) * (n : ℝ) ^ (-q * (p - 1) / p) := by
            have h1' := Real.rpow_le_rpow_of_nonpos (by positivity : (0 : ℝ) < (n : ℝ) ^ γ / 2)
              hm_ge_half (by linarith : 1 - q ≤ 0)
            rw [Real.div_rpow (by positivity) (by norm_num), div_eq_mul_inv,
              ← Real.rpow_neg (by norm_num), ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ n)] at h1'
            have hexp1 : γ * (1 - q) = -q * (p - 1) / p := by
              simp only [γ]
              field_simp [hp0.ne', show q - 1 ≠ 0 by linarith]
              ring
            rw [hexp1] at h1'
            rw [mul_comm _ ((2 : ℝ) ^ (-(1 - q))), show -(1 - q) = q - 1 by ring] at h1'
            exact h1'
          rw [hmb_eq]
          calc (1 / 3 : ℝ) ^ q * (m : ℝ) ^ (1 - q)
              ≤ (1 / 3 : ℝ) ^ q * (2 ^ (q - 1) * (n : ℝ) ^ (-q * (p - 1) / p)) :=
                mul_le_mul_of_nonneg_left hm_pow (by positivity)
            _ = (1 / 3 : ℝ) ^ q * 2 ^ (q - 1) * (n : ℝ) ^ (-q * (p - 1) / p) := by ring
        have h3 : (r : ℝ) * rc ^ q ≤ 3 ^ (q - 1) * (n : ℝ) ^ (-q * (p - 1) / p) := by
          refine (rc_pow_bound (by positivity) hrc_pos.le (rc_le_inv ha_pos (by positivity) (by simp only [rc]))
            (by positivity) hr_ge_n3 hq1).trans ?_
          have hexp_le : (n : ℝ) ^ (1 - q) ≤ (n : ℝ) ^ (-q * (p - 1) / p) := by
            refine Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1) ?_
            rw [le_div_iff₀ hp0]
            linarith only [hpq]
          exact mul_le_mul_of_nonneg_left hexp_le (by positivity)
        have htot : ∑ i, y i ^ q ≤ C₂ * (n : ℝ) ^ (-q * (p - 1) / p) := by
          rw [hsum_y, h1]
          simp only [C₂]
          linarith only [h2, h3]
        have hpow := Real.rpow_le_rpow (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (hy_pos i).le q)
          htot (by positivity : 0 ≤ 1 / q)
        rw [← lpNorm_eq_sum_rpow q fun i => (hy_pos i).le,
          Real.mul_rpow hC₂_pos.le (Real.rpow_nonneg (by positivity) _),
          ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ n)] at hpow
        have hexp : -q * (p - 1) / p * (1 / q) = -(p - 1) / p := by
          field_simp [hq0.ne']
        rwa [hexp] at hpow
      have hy_ratio_le : lpNorm q y / lpNorm p y ≤ 3 * C₂ ^ (1 / q) * (n : ℝ) ^ (-α) := by
        have hyp_pos : 0 < lpNorm p y := lpNorm_pos hn1 hy_pos
        have hdiv : lpNorm q y / lpNorm p y ≤
            (C₂ ^ (1 / q) * (n : ℝ) ^ (-(p - 1) / p)) / ((1 / 3 : ℝ) * (n : ℝ) ^ (-γ * (p - 1) / p)) :=
          div_le_div₀ (by positivity) hyq_le (by positivity) hyp_ge
        have hrhs_eq : (C₂ ^ (1 / q) * (n : ℝ) ^ (-(p - 1) / p)) / ((1 / 3 : ℝ) * (n : ℝ) ^ (-γ * (p - 1) / p)) =
            3 * C₂ ^ (1 / q) * (n : ℝ) ^ (-α) := by
          have hnp : (0 : ℝ) < n := by positivity
          have hexp_eq : (n : ℝ) ^ (-(p - 1) / p) / (n : ℝ) ^ (-γ * (p - 1) / p) = (n : ℝ) ^ (-α) := by
            rw [← Real.rpow_sub hnp]
            congr 1
            simp only [γ, α]
            field_simp [hp0.ne', show q - 1 ≠ 0 by linarith]
            ring
          rw [← hexp_eq]
          ring
        exact hdiv.trans_eq hrhs_eq
      refine ⟨y, z, hy_valid, hz_valid, ?_⟩
      have hM_nonneg : 0 ≤ linfNorm (coordDiv z y) :=
        le_trans (abs_nonneg _)
          (le_ciSup (Finite.bddAbove_range (fun i => |coordDiv z y i|)) (⟨0, hn1⟩ : Fin n))
      have hy_ratio_nonneg : 0 ≤ lpNorm q y / lpNorm p y :=
        div_nonneg (lpNorm_nonneg q y) (lpNorm_nonneg p y)
      have hc_le : c ≤ c₁ / (3 * (3 * C₂ ^ (1 / q))) := min_le_left _ _
      calc c * (n : ℝ) ^ α * linfNorm (coordDiv z y) * (lpNorm q y / lpNorm p y)
          ≤ (c₁ / (3 * (3 * C₂ ^ (1 / q)))) * (n : ℝ) ^ α * 3 * (3 * C₂ ^ (1 / q) * (n : ℝ) ^ (-α)) := by
            gcongr
        _ = c₁ * ((n : ℝ) ^ α * (n : ℝ) ^ (-α)) := by
            have : (3 * C₂ ^ (1 / q)) ≠ 0 := by positivity
            field_simp [this]
        _ = c₁ := by
            have hnp : (0 : ℝ) < n := by positivity
            rw [← Real.rpow_add hnp, add_neg_cancel, Real.rpow_zero, mul_one]
        _ ≤ lpNorm q z / lpNorm p z := hz_ratio_ge
    · have hn_lt : n < N₀ := lt_of_not_ge hn_big
      have hn1 : 1 ≤ n := by omega
      let u : Fin n → ℝ := fun _ => (n : ℝ)⁻¹
      have hu_pos : ∀ i, 0 < u i := fun _ => by positivity
      have hu_lt1 : ∀ i, u i < 1 := fun _ => by
        simp only [u]
        rw [inv_lt_one_iff₀]
        right
        exact_mod_cast (by omega : 1 < n)
      have hu_sum : ∑ i, u i = 1 := by
        simp only [u, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        field_simp [show (n : ℝ) ≠ 0 by positivity]
      have hu_valid : ValidVec u := ⟨fun i => ⟨hu_pos i, hu_lt1 i⟩, hu_sum⟩
      have hM_eq : linfNorm (coordDiv u u) = 1 := by
        have hconst : coordDiv u u = fun _ => 1 := by
          ext i; simp only [coordDiv, div_self (hu_pos i).ne']
        rw [hconst, linfNorm]
        have : Nonempty (Fin n) := ⟨⟨0, hn1⟩⟩
        simp
      have hc_le : c ≤ (N₀ : ℝ) ^ (-α) := min_le_right _ _
      have hn_pow : (n : ℝ) ^ α ≤ (N₀ : ℝ) ^ α :=
        Real.rpow_le_rpow (by positivity) (by exact_mod_cast hn_lt.le) hα_pos.le
      have hy_pos : 0 < lpNorm q u / lpNorm p u :=
        div_pos (lpNorm_pos hn1 hu_pos) (lpNorm_pos hn1 hu_pos)
      refine ⟨u, u, hu_valid, hu_valid, ?_⟩
      rw [hM_eq, mul_one]
      calc c * (n : ℝ) ^ α * (lpNorm q u / lpNorm p u)
          ≤ (N₀ : ℝ) ^ (-α) * (N₀ : ℝ) ^ α * (lpNorm q u / lpNorm p u) := by
            gcongr
        _ = lpNorm q u / lpNorm p u := by
            have hN0_pos : (0 : ℝ) < N₀ := by positivity
            rw [← Real.rpow_add hN0_pos, neg_add_cancel, Real.rpow_zero, one_mul]
