import OMAReductions.R_oeis_a253261_R1



namespace OMA.A253261


def Braz (n : ℕ) : Prop :=
  ∃ b : ℕ, 1 < b ∧ b < n - 1 ∧ ∀ d ∈ Nat.digits b n, d = n % b

open Finset

lemma sum_range_even_odd {M : Type*} [AddCommMonoid M] (f : ℕ → M) (n : ℕ) :
    ∑ k ∈ range (2 * n), f k = ∑ e ∈ range n, (f (2 * e) + f (2 * e + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih, sum_range_succ]
    abel

def ZF (d : ℕ) (a c : ℤ) (s : ℕ) : ℤ := ∑ e ∈ range (s + 1),
  (Nat.choose (2 * s + 1) (2 * e) : ℤ) * a ^ (2 * s + 1 - 2 * e) * c ^ (2 * e) * ((d : ℤ) + 1) ^ (s - e) * (d : ℤ) ^ e

def YF (d : ℕ) (a c : ℤ) (s : ℕ) : ℤ := ∑ e ∈ range (s + 1),
  (Nat.choose (2 * s + 1) (2 * e + 1) : ℤ) * a ^ (2 * s - 2 * e) * c ^ (2 * e + 1) * ((d : ℤ) + 1) ^ (s - e) * (d : ℤ) ^ e

lemma bin (d : ℕ) (a c : ℤ) (s : ℕ) :
    ((a : ℝ) * Real.sqrt (d + 1) + c * Real.sqrt d) ^ (2 * s + 1)
      = (ZF d a c s : ℝ) * Real.sqrt (d + 1) + (YF d a c s : ℝ) * Real.sqrt d := by
  have h1 : Real.sqrt (d + 1) ^ 2 = (d : ℝ) + 1 := Real.sq_sqrt (by positivity)
  have h2 : Real.sqrt d ^ 2 = (d : ℝ) := Real.sq_sqrt (by positivity)
  rw [add_comm, add_pow, show 2 * s + 1 + 1 = 2 * (s + 1) by ring, sum_range_even_odd]
  unfold ZF YF
  push_cast
  rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun e he => ?_)
  have he' : e ≤ s := by simpa [Nat.lt_succ_iff] using he
  have e1 : 2 * s + 1 - 2 * e = 2 * (s - e) + 1 := by omega
  have e3 : 2 * s - 2 * e = 2 * (s - e) := by omega
  rw [e1, e3]
  have p1 : ((c : ℝ) * Real.sqrt d) ^ (2 * e) = (c : ℝ) ^ (2 * e) * (d : ℝ) ^ e := by
    rw [mul_pow, pow_mul, pow_mul, h2]
  have p2 : ((a : ℝ) * Real.sqrt (d + 1)) ^ (2 * (s - e) + 1)
      = (a : ℝ) ^ (2 * (s - e) + 1) * ((d : ℝ) + 1) ^ (s - e) * Real.sqrt (d + 1) := by
    rw [mul_pow, pow_succ (Real.sqrt _), pow_mul (Real.sqrt _), h1]; ring
  have p3 : ((c : ℝ) * Real.sqrt d) ^ (2 * e + 1)
      = (c : ℝ) ^ (2 * e + 1) * (d : ℝ) ^ e * Real.sqrt d := by
    rw [mul_pow, pow_succ (Real.sqrt _), pow_mul (Real.sqrt _), h2]; ring
  have p4 : ((a : ℝ) * Real.sqrt (d + 1)) ^ (2 * (s - e))
      = (a : ℝ) ^ (2 * (s - e)) * ((d : ℝ) + 1) ^ (s - e) := by
    rw [mul_pow, pow_mul, pow_mul, h1]
  rw [p1, p2, p3, p4]
  ring

lemma irr_sqrt (d : ℕ) (hd : 1 ≤ d) : Irrational (Real.sqrt ((d : ℝ) * (d + 1))) := by
  refine irrational_nrt_of_notint_nrt 2 ((d : ℤ) * (d + 1)) ?_ ?_ (by norm_num)
  · rw [Real.sq_sqrt (by positivity)]; push_cast; ring
  · rintro ⟨z, hz⟩
    have hz0 : (0 : ℝ) ≤ z := hz ▸ Real.sqrt_nonneg _
    have hz2 : (z : ℝ) ^ 2 = (d : ℝ) * (d + 1) := by
      rw [← hz, Real.sq_sqrt (by positivity)]
    have hz3 : z ^ 2 = (d : ℤ) * (d + 1) := by exact_mod_cast hz2
    have hz0' : 0 ≤ z := by exact_mod_cast hz0
    have hd' : (1 : ℤ) ≤ d := by exact_mod_cast hd
    by_cases h : z ≤ d
    · nlinarith
    · nlinarith

lemma li (d : ℕ) (hd : 1 ≤ d) (x y : ℤ)
    (h : (x : ℝ) * Real.sqrt (d + 1) + y * Real.sqrt d = 0) : x = 0 ∧ y = 0 := by
  have h1 : Real.sqrt (d + 1) ^ 2 = (d : ℝ) + 1 := Real.sq_sqrt (by positivity)
  have h2 : Real.sqrt d ^ 2 = (d : ℝ) := Real.sq_sqrt (by positivity)
  have hm : Real.sqrt ((d : ℝ) * (d + 1)) = Real.sqrt d * Real.sqrt (d + 1) :=
    Real.sqrt_mul (by positivity) _
  by_cases hy : y = 0
  · subst hy
    simp only [Int.cast_zero, zero_mul, add_zero, mul_eq_zero] at h
    refine ⟨?_, rfl⟩
    rcases h with h | h
    · exact_mod_cast h
    · have : (0 : ℝ) < Real.sqrt (d + 1) := Real.sqrt_pos.2 (by positivity)
      linarith
  · exfalso
    have hy' : (y : ℝ) ≠ 0 := by exact_mod_cast hy
    have key : Real.sqrt ((d : ℝ) * (d + 1)) = -((x : ℝ) * (d + 1)) / y := by
      rw [hm, eq_div_iff hy']
      have : (x : ℝ) * Real.sqrt (d + 1) * Real.sqrt (d + 1) + y * Real.sqrt d * Real.sqrt (d + 1) = 0 := by
        rw [← add_mul, h, zero_mul]
      have h3 : Real.sqrt (d + 1) * Real.sqrt (d + 1) = (d : ℝ) + 1 := Real.mul_self_sqrt (by positivity)
      linear_combination this - (x : ℝ) * h3
    apply irr_sqrt d hd
    refine ⟨(-((x : ℚ) * (d + 1)) / y), ?_⟩
    rw [key]; push_cast; rfl


noncomputable def eps (d : ℕ) : ℝ := Real.sqrt (d + 1) + Real.sqrt d

lemma sq1 (d : ℕ) : Real.sqrt ((d : ℝ) + 1) ^ 2 = (d : ℝ) + 1 := Real.sq_sqrt (by positivity)
lemma sq2 (d : ℕ) : Real.sqrt (d : ℝ) ^ 2 = (d : ℝ) := Real.sq_sqrt (by positivity)

lemma eps_pos (d : ℕ) : 0 < eps d := by
  unfold eps
  have : 0 < Real.sqrt ((d : ℝ) + 1) := Real.sqrt_pos.2 (by positivity)
  have := Real.sqrt_nonneg (d : ℝ)
  linarith

lemma eps_pow (d s : ℕ) : eps d ^ (2 * s + 1)
    = (ZF d 1 1 s : ℝ) * Real.sqrt (d + 1) + (YF d 1 1 s : ℝ) * Real.sqrt d := by
  have := bin d 1 1 s
  push_cast at this
  unfold eps
  rw [← this]; ring_nf

lemma step_id (d : ℕ) (Z Y Z' Y' : ℤ) (hZ : Z' = (2 * d + 1) * Z - 2 * d * Y)
    (hY : Y' = (2 * d + 1) * Y - 2 * (d + 1) * Z) :
    (Z : ℝ) * Real.sqrt (d + 1) + Y * Real.sqrt d
      = ((Z' : ℝ) * Real.sqrt (d + 1) + Y' * Real.sqrt d) * eps d ^ 2 := by
  have hu := sq1 d
  have hv := sq2 d
  have hZ' : (Z' : ℝ) = (2 * d + 1) * Z - 2 * d * Y := by rw [hZ]; push_cast; ring
  have hY' : (Y' : ℝ) = (2 * d + 1) * Y - 2 * (d + 1) * Z := by rw [hY]; push_cast; ring
  rw [hZ', hY']
  unfold eps
  generalize Real.sqrt ((d : ℝ) + 1) = u at *
  generalize Real.sqrt (d : ℝ) = v at *
  have e1 : (Z : ℝ) * u + Y * v = Z * u + Y * v := rfl
  linear_combination (-(((2 * d + 1) * Z - 2 * d * Y : ℝ)) * u - 2 * ((2 * d + 1) * Z - 2 * d * Y) * v - ((2 * d + 1) * Y - 2 * (d + 1) * Z) * v) * hu + (-(((2 * d + 1) * Z - 2 * d * Y : ℝ)) * u - 2 * ((2 * d + 1) * Y - 2 * (d + 1) * Z) * u - ((2 * d + 1) * Y - 2 * (d + 1) * Z) * v) * hv


lemma descent (d : ℕ) (hd : 1 ≤ d) : ∀ n : ℕ, ∀ Z Y : ℤ, 1 ≤ Z → Z ≤ n →
    ((d : ℤ) + 1) * Z ^ 2 - d * Y ^ 2 = 1 →
    ∃ i : ℤ, Odd i ∧ (Z : ℝ) * Real.sqrt (d + 1) + Y * Real.sqrt d = eps d ^ i := by
  have hd' : (1 : ℤ) ≤ d := by exact_mod_cast hd
  have hε := eps_pos d
  intro n
  induction n with
  | zero => intro Z Y h1 h2; omega
  | succ n ih =>
    have core : ∀ Z Y : ℤ, 1 ≤ Z → Z ≤ (n + 1 : ℕ) → ((d : ℤ) + 1) * Z ^ 2 - d * Y ^ 2 = 1 → 0 ≤ Y →
        ∃ i : ℤ, Odd i ∧ (Z : ℝ) * Real.sqrt (d + 1) + Y * Real.sqrt d = eps d ^ i := by
      intro Z Y h1 h2 h3 hY
      by_cases hZ1 : Z = 1
      · subst hZ1
        have hY2 : Y ^ 2 = 1 := by
          have : (d : ℤ) * (Y ^ 2 - 1) = 0 := by linarith
          rcases mul_eq_zero.1 this with h | h
          · omega
          · linarith
        have hY1 : Y = 1 := by
          have : Y = 0 ∨ 1 ≤ Y := by omega
          rcases this with h | h
          · subst h; simp at hY2
          · nlinarith
        subst hY1
        refine ⟨1, odd_one, ?_⟩
        simp [eps]
      · have hZ2 : 2 ≤ Z := by omega
        have hYZ : Z < Y := by
          by_contra hc
          have h4 : Y ^ 2 ≤ Z ^ 2 := by nlinarith
          have h5 : (d : ℤ) * Y ^ 2 ≤ d * Z ^ 2 := mul_le_mul_of_nonneg_left h4 (by omega)
          nlinarith
        set Z' := (2 * (d : ℤ) + 1) * Z - 2 * d * Y with hZ'
        set Y' := (2 * (d : ℤ) + 1) * Y - 2 * (d + 1) * Z with hY'
        have hpos : 0 < Z' := by
          have : 0 < (2 * (d : ℤ) + 1) ^ 2 * Z ^ 2 - (2 * d * Y) ^ 2 := by nlinarith
          nlinarith
        have hlt : Z' < Z := by nlinarith
        have heq : ((d : ℤ) + 1) * Z' ^ 2 - d * Y' ^ 2 = 1 := by
          rw [hZ', hY']; nlinarith
        obtain ⟨i, hi, hi2⟩ := ih Z' Y' (by omega) (by omega) heq
        refine ⟨i + 2, hi.add_even even_two, ?_⟩
        rw [step_id d Z Y Z' Y' rfl rfl, hi2, zpow_add₀ hε.ne']
        norm_num
    intro Z Y h1 h2 h3
    by_cases hY : 0 ≤ Y
    · exact core Z Y h1 h2 h3 hY
    · obtain ⟨i, hi, hi2⟩ := core Z (-Y) h1 h2 (by rw [neg_sq]; exact h3) (by omega)
      refine ⟨-i, hi.neg, ?_⟩
      rw [zpow_neg, ← hi2]
      symm
      apply inv_eq_of_mul_eq_one_right
      have h3' : (((d : ℝ) + 1) * (Z : ℝ) ^ 2 - d * (Y : ℝ) ^ 2) = 1 := by exact_mod_cast h3
      push_cast
      nlinarith [sq1 d, sq2 d]


lemma eps_gt_one (d : ℕ) (hd : 1 ≤ d) : 1 < eps d := by
  unfold eps
  have h1 : (1 : ℝ) < Real.sqrt ((d : ℝ) + 1) := by
    rw [Real.lt_sqrt (by norm_num)]
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have := Real.sqrt_nonneg (d : ℝ)
  linarith

lemma classify (d : ℕ) (hd : 1 ≤ d) (Z Y : ℕ) (hZ : 1 ≤ Z) (hY : 1 ≤ Y)
    (h : ((d : ℤ) + 1) * (Z : ℤ) ^ 2 - d * (Y : ℤ) ^ 2 = 1) :
    ∃ s : ℕ, (Z : ℤ) = ZF d 1 1 s ∧ (Y : ℤ) = YF d 1 1 s := by
  obtain ⟨i, hi, hi2⟩ := descent d hd Z (Z : ℤ) Y (by exact_mod_cast hZ) (by simp) h
  have hg := eps_gt_one d hd
  have hu : (1 : ℝ) < Real.sqrt ((d : ℝ) + 1) := by
    rw [Real.lt_sqrt (by norm_num)]
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hpos : (1 : ℝ) < (Z : ℝ) * Real.sqrt (d + 1) + (Y : ℝ) * Real.sqrt d := by
    have : (1 : ℝ) ≤ Z := by exact_mod_cast hZ
    have := Real.sqrt_nonneg (d : ℝ)
    nlinarith [(Nat.cast_nonneg Y : (0 : ℝ) ≤ Y)]
  have hi0 : 0 < i := by
    by_contra hc
    have : eps d ^ i < 1 := zpow_lt_one_of_neg₀ hg (by obtain ⟨k, hk⟩ := hi; omega)
    push_cast at hi2
    linarith
  obtain ⟨k, hk⟩ := hi
  have hk0 : 0 ≤ k := by omega
  obtain ⟨s, rfl⟩ : ∃ s : ℕ, k = s := ⟨k.toNat, by omega⟩
  refine ⟨s, ?_⟩
  have e1 : (eps d) ^ i = eps d ^ (2 * s + 1) := by
    rw [hk]; rw [show (2 * (s : ℤ) + 1) = ((2 * s + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
  rw [e1, eps_pow] at hi2
  push_cast at hi2
  have := li d hd ((Z : ℤ) - ZF d 1 1 s) ((Y : ℤ) - YF d 1 1 s) (by push_cast; linarith)
  omega


lemma mul_index (d : ℕ) (hd : 1 ≤ d) (s t : ℕ) :
    ZF d 1 1 (2 * s * t + s + t) = ZF d (ZF d 1 1 s) (YF d 1 1 s) t ∧
    YF d 1 1 (2 * s * t + s + t) = YF d (ZF d 1 1 s) (YF d 1 1 s) t := by
  have h1 := eps_pow d (2 * s * t + s + t)
  have h2 : eps d ^ (2 * (2 * s * t + s + t) + 1) = (eps d ^ (2 * s + 1)) ^ (2 * t + 1) := by
    rw [← pow_mul]; congr 1; ring
  rw [h2, eps_pow d s] at h1
  have h3 := bin d (ZF d 1 1 s) (YF d 1 1 s) t
  rw [h3] at h1
  have := li d hd (ZF d (ZF d 1 1 s) (YF d 1 1 s) t - ZF d 1 1 (2 * s * t + s + t))
    (YF d (ZF d 1 1 s) (YF d 1 1 s) t - YF d 1 1 (2 * s * t + s + t)) (by push_cast; linarith)
  omega

def YQ (d : ℕ) (a c : ℤ) (t : ℕ) : ℤ := ∑ e ∈ range (t + 1),
  (Nat.choose (2 * t + 1) (2 * e + 1) : ℤ) * a ^ (2 * t - 2 * e) * c ^ (2 * e) * ((d : ℤ) + 1) ^ (t - e) * (d : ℤ) ^ e

lemma YF_eq (d : ℕ) (a c : ℤ) (t : ℕ) : YF d a c t = c * YQ d a c t := by
  unfold YF YQ
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun e _ => ?_)
  rw [pow_succ]; ring

lemma YQ_ge (d : ℕ) (a c : ℤ) (ha : 0 ≤ a) (hc : 0 ≤ c) (t : ℕ) :
    (2 * t + 1 : ℤ) * a ^ (2 * t) * ((d : ℤ) + 1) ^ t ≤ YQ d a c t := by
  unfold YQ
  have hnn : ∀ e ∈ range (t + 1), 0 ≤ (Nat.choose (2 * t + 1) (2 * e + 1) : ℤ) * a ^ (2 * t - 2 * e) * c ^ (2 * e) * ((d : ℤ) + 1) ^ (t - e) * (d : ℤ) ^ e := by
    intro e _
    positivity
  refine le_trans (le_of_eq ?_) (Finset.single_le_sum hnn (Finset.mem_range.2 (Nat.succ_pos t)))
  simp

lemma Y_gt_one (d : ℕ) (s : ℕ) (hs : 1 ≤ s) : 1 < YF d 1 1 s := by
  rw [YF_eq]
  have := YQ_ge d 1 1 (by norm_num) (by norm_num) s
  simp at this
  have h2 : (1 : ℤ) ≤ ((d : ℤ) + 1) ^ s := one_le_pow₀ (by omega)
  have h3 : (3 : ℤ) ≤ 2 * s + 1 := by omega
  nlinarith


def TT (d u e : ℕ) : ℤ := (Nat.choose (2 * u + 1) (2 * e) : ℤ) * ((d : ℤ) + 1) ^ (u - e) * (d : ℤ) ^ e

lemma ZF_split (d u : ℕ) : ZF d 1 1 u = (∑ e ∈ range u, TT d u e) + (2 * u + 1 : ℤ) * (d : ℤ) ^ u := by
  unfold ZF
  rw [Finset.sum_range_succ]
  congr 1
  · refine Finset.sum_congr rfl (fun e _ => ?_)
    unfold TT; simp
  · have : (Nat.choose (2 * u + 1) (2 * u) : ℤ) = 2 * u + 1 := by
      rw [Nat.choose_succ_self_right]; push_cast; ring
    simp [this]

lemma dvd_TT (d u e : ℕ) (he : e < u) : ((d : ℤ) + 1) ∣ TT d u e := by
  unfold TT
  apply Dvd.dvd.mul_right
  apply Dvd.dvd.mul_left
  exact dvd_pow_self _ (by omega)

lemma dvd_TT2 (d u e : ℕ) (he : e < u) (hu : 2 ≤ u) (hp : (2 * u + 1).Prime) (hb : 2 * u + 1 = d + 1) :
    ((d : ℤ) + 1) ^ 2 ∣ TT d u e := by
  unfold TT
  by_cases h0 : e = 0
  · subst h0
    simpa using pow_dvd_pow ((d : ℤ) + 1) hu
  · have h1 : (2 * u + 1) ∣ Nat.choose (2 * u + 1) (2 * e) :=
      hp.dvd_choose_self (by omega) (by omega)
    have h2 : ((d : ℤ) + 1) ∣ (Nat.choose (2 * u + 1) (2 * e) : ℤ) := by
      have : ((d : ℤ) + 1) = ((2 * u + 1 : ℕ) : ℤ) := by rw [hb]; push_cast; ring
      rw [this]; exact_mod_cast h1
    have h3 : ((d : ℤ) + 1) ∣ ((d : ℤ) + 1) ^ (u - e) := dvd_pow_self _ (by omega)
    rw [pow_two, mul_assoc]
    exact (mul_dvd_mul h2 h3).mul_right _ |>.trans (by rw [mul_assoc])


lemma ZF_pos (d : ℕ) (hd : 1 ≤ d) (s : ℕ) : 0 < ZF d 1 1 s := by
  rw [ZF_split]
  have h1 : 0 ≤ ∑ e ∈ range s, TT d s e := Finset.sum_nonneg (fun e _ => by unfold TT; positivity)
  have h2 : (0 : ℤ) < (2 * s + 1 : ℤ) * (d : ℤ) ^ s := by
    have : (1 : ℤ) ≤ (d : ℤ) ^ s := one_le_pow₀ (by exact_mod_cast hd)
    positivity
  linarith

theorem key (d : ℕ) (hd : 1 ≤ d) (s : ℕ) (hs : 2 ≤ s) (p : ℕ) (hp : p.Prime)
    (h : ((d : ℤ) + 1) * (((d : ℤ) + 1) ^ s) ^ 2 - d * (p : ℤ) ^ 2 = 1) : d + 1 = 3 ∧ s = 2 := by
  have hZ1 : 1 ≤ (d + 1) ^ s := Nat.one_le_pow _ _ (by omega)
  obtain ⟨u, hu1, hu2⟩ := classify d hd ((d + 1) ^ s) p hZ1 hp.one_lt.le (by push_cast; exact h)
  push_cast at hu1 hu2
  have hu0 : 1 ≤ u := by
    by_contra hc
    have : u = 0 := by omega
    subst this
    simp [ZF] at hu1
    have : (2 : ℤ) ≤ ((d : ℤ) + 1) ^ s := by
      calc (2 : ℤ) ≤ (d : ℤ) + 1 := by omega
        _ = ((d : ℤ) + 1) ^ 1 := (pow_one _).symm
        _ ≤ ((d : ℤ) + 1) ^ s := pow_le_pow_right₀ (by omega) (by omega)
    omega
  
  have hprime : (2 * u + 1).Prime := by
    by_contra hnp
    obtain ⟨m, hm1, hm2, hm3⟩ := Nat.exists_dvd_of_not_prime2 (by omega) hnp
    obtain ⟨k, hk⟩ := hm1
    have hmodd : Odd m := by
      have : Odd (m * k) := by rw [← hk]; exact ⟨u, rfl⟩
      exact (Nat.odd_mul.1 this).1
    have hkodd : Odd k := by
      have : Odd (m * k) := by rw [← hk]; exact ⟨u, rfl⟩
      exact (Nat.odd_mul.1 this).2
    obtain ⟨s0, hs0⟩ := hmodd
    obtain ⟨t, ht⟩ := hkodd
    have hs0' : 1 ≤ s0 := by omega
    have ht' : 1 ≤ t := by
      by_contra hc
      have : t = 0 := by omega
      subst this
      simp at ht; subst ht; simp at hk; omega
    have hu : u = 2 * s0 * t + s0 + t := by
      rw [hs0, ht] at hk; nlinarith
    subst hu
    obtain ⟨_, hY⟩ := mul_index d hd s0 t
    rw [hY, YF_eq] at hu2
    have hc := Y_gt_one d s0 hs0'
    have ha : 0 < ZF d 1 1 s0 := ZF_pos d hd s0
    have hq := YQ_ge d (ZF d 1 1 s0) (YF d 1 1 s0) ha.le (by omega) t
    have hq2 : 1 < YQ d (ZF d 1 1 s0) (YF d 1 1 s0) t := by
      have h1 : (1 : ℤ) ≤ (ZF d 1 1 s0) ^ (2 * t) := one_le_pow₀ (by omega)
      have h2 : (1 : ℤ) ≤ ((d : ℤ) + 1) ^ t := one_le_pow₀ (by omega)
      have h3 : (3 : ℤ) ≤ 2 * t + 1 := by omega
      have h4 : 1 ≤ (ZF d 1 1 s0) ^ (2 * t) * (((d : ℤ) + 1) ^ t) := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left h4 (show (0 : ℤ) ≤ 2 * t + 1 by omega)]
    have hirr := (Nat.prime_iff_prime_int.mp hp).irreducible
    rcases hirr.isUnit_or_isUnit hu2 with h | h
    · rw [Int.isUnit_iff] at h; omega
    · rw [Int.isUnit_iff] at h; omega
  have hdvd1 : ((d : ℤ) + 1) ∣ (2 * u + 1 : ℤ) * (d : ℤ) ^ u := by
    have : (2 * u + 1 : ℤ) * (d : ℤ) ^ u = ((d : ℤ) + 1) ^ s - ∑ e ∈ range u, TT d u e := by
      rw [hu1, ZF_split]; ring
    rw [this]
    exact dvd_sub (dvd_pow_self _ (by omega))
      (Finset.dvd_sum fun e he => dvd_TT d u e (Finset.mem_range.1 he))
  have hcop : IsCoprime ((d : ℤ) + 1) ((d : ℤ) ^ u) := by
    apply IsCoprime.pow_right; exact ⟨1, -1, by ring⟩
  have hdvd2 : ((d : ℤ) + 1) ∣ (2 * u + 1 : ℤ) := hcop.dvd_of_dvd_mul_right hdvd1
  have hdvd3 : d + 1 ∣ 2 * u + 1 := by exact_mod_cast hdvd2
  have hb : 2 * u + 1 = d + 1 := ((Nat.dvd_prime hprime).1 hdvd3).resolve_left (by omega) |>.symm
  by_cases hu2' : u = 1
  · subst hu2'
    have hd2 : d = 2 := by omega
    subst hd2
    refine ⟨rfl, ?_⟩
    simp [ZF_split, TT, Finset.sum_range_succ] at hu1
    have h9 : (3 : ℕ) ^ s = 3 ^ 2 := by
      have : (3 : ℕ) ^ s = 9 := by exact_mod_cast hu1
      rw [this]; norm_num
    exact Nat.pow_right_injective (by norm_num : 2 ≤ 3) h9
  · exfalso
    have hu3 : 2 ≤ u := by omega
    have hdv : ((d : ℤ) + 1) ^ 2 ∣ ∑ e ∈ range u, TT d u e :=
      Finset.dvd_sum fun e he => dvd_TT2 d u e (Finset.mem_range.1 he) hu3 hprime hb
    have hdv2 : ((d : ℤ) + 1) ^ 2 ∣ ((d : ℤ) + 1) ^ s := pow_dvd_pow _ hs
    have hdv3 : ((d : ℤ) + 1) ^ 2 ∣ (2 * u + 1 : ℤ) * (d : ℤ) ^ u := by
      have : (2 * u + 1 : ℤ) * (d : ℤ) ^ u = ((d : ℤ) + 1) ^ s - ∑ e ∈ range u, TT d u e := by
        rw [hu1, ZF_split]; ring
      rw [this]; exact dvd_sub hdv2 hdv
    have hb' : (2 * u + 1 : ℤ) = (d : ℤ) + 1 := by exact_mod_cast hb
    rw [hb', pow_two] at hdv3
    have h4 : ((d : ℤ) + 1) ∣ (d : ℤ) ^ u := by
      have := (mul_dvd_mul_iff_left (show ((d : ℤ) + 1) ≠ 0 by omega)).1 hdv3
      exact this
    have h5 : IsUnit ((d : ℤ) + 1) := hcop.isUnit_of_dvd' (dvd_refl _) h4
    rw [Int.isUnit_iff] at h5
    omega


lemma sq_rep (p b k : ℕ) (hp : p.Prime) (hb : 2 ≤ b) (hk : 2 ≤ k)
    (hR : ∑ i ∈ range k, b ^ i = p ^ 2) (hlt : b + 1 < p ^ 2) : p = 11 := by
  obtain ⟨j, hj | hj⟩ := Nat.even_or_odd' k
  · exfalso
    subst hj
    have hsplit : ∑ i ∈ range (2 * j), b ^ i = (∑ i ∈ range j, b ^ i) * (1 + b ^ j) := by
      rw [two_mul, Finset.sum_range_add]
      simp_rw [pow_add, ← Finset.mul_sum]
      ring
    rw [hsplit] at hR
    set A := ∑ i ∈ range j, b ^ i with hA
    have hj1 : 1 ≤ j := by omega
    by_cases hj2 : j = 1
    · subst hj2
      simp [hA] at hR
      omega
    · have hj3 : 2 ≤ j := by omega
      have hA2 : 1 + b ≤ A := by
        have : ∑ i ∈ range 2, b ^ i ≤ A :=
          Finset.sum_le_sum_of_subset (Finset.range_mono hj3)
        simpa [Finset.sum_range_succ] using this
      have hAB : A < 1 + b ^ j := by
        have := Nat.geomSum_lt hb (s := range j) (n := j) (fun k hk => Finset.mem_range.1 hk)
        omega
      have hAd : A ∣ p ^ 2 := ⟨_, hR.symm⟩
      have hBd : (1 + b ^ j) ∣ p ^ 2 := ⟨A, by rw [← hR]; ring⟩
      obtain ⟨i1, hi1, hi1'⟩ := (Nat.dvd_prime_pow hp).1 hAd
      obtain ⟨i2, hi2, hi2'⟩ := (Nat.dvd_prime_pow hp).1 hBd
      have hprod : p ^ (i1 + i2) = p ^ 2 := by rw [pow_add, ← hi1', ← hi2', hR]
      have := Nat.pow_right_injective hp.two_le hprod
      have hi1pos : i1 ≠ 0 := by
        rintro rfl; simp at hi1'; omega
      have hi2pos : i2 ≠ 0 := by
        rintro rfl; simp at hi2'; have := Nat.one_le_pow j b (by omega); omega
      have : i1 = i2 := by omega
      subst this
      omega
  · have hs : 1 ≤ j := by omega
    subst hj
    by_cases hj2 : j = 1
    · exfalso
      subst hj2
      simp [Finset.sum_range_succ] at hR
      have h1 : b < p := by nlinarith
      have h2 : p < b + 1 := by nlinarith
      omega
    · have hj3 : 2 ≤ j := by omega
      obtain ⟨d, rfl⟩ : ∃ d, b = d + 1 := ⟨b - 1, by omega⟩
      have hd : 1 ≤ d := by omega
      have h1 := geom_sum_mul ((d : ℤ) + 1) (2 * j + 1)
      have h2 : ∑ i ∈ range (2 * j + 1), ((d : ℤ) + 1) ^ i = (p : ℤ) ^ 2 := by exact_mod_cast hR
      rw [h2] at h1
      have h3 : ((d : ℤ) + 1) * (((d : ℤ) + 1) ^ j) ^ 2 - d * (p : ℤ) ^ 2 = 1 := by
        have : ((d : ℤ) + 1) ^ (2 * j + 1) = ((d : ℤ) + 1) * (((d : ℤ) + 1) ^ j) ^ 2 := by ring
        rw [this] at h1; linarith
      obtain ⟨hd3, hj5⟩ := key d hd j hj3 p hp h3
      have hd2 : d = 2 := by omega
      subst hd2; subst hj5
      have : p ^ 2 = 11 ^ 2 := by rw [← hR]; decide
      exact Nat.pow_left_injective (by norm_num) this


lemma ofDigits_rep (b d k : ℕ) : Nat.ofDigits b (List.replicate k d) = d * ∑ i ∈ range k, b ^ i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, Nat.ofDigits_cons, ih, Finset.sum_range_succ']
    simp_rw [pow_succ]
    rw [← Finset.sum_mul, mul_add]
    simp
    ring

lemma braz_rep (n : ℕ) (h : Braz n) :
    ∃ b k d : ℕ, 2 ≤ b ∧ 2 ≤ k ∧ 1 ≤ d ∧ d < b ∧ b + 1 < n ∧ n = d * ∑ i ∈ range k, b ^ i := by
  obtain ⟨b, hb1, hb2, hd⟩ := h
  have hrep : Nat.digits b n = List.replicate (Nat.digits b n).length (n % b) := by
    rw [List.eq_replicate_iff]; exact ⟨rfl, hd⟩
  have hn : n = (n % b) * ∑ i ∈ range (Nat.digits b n).length, b ^ i := by
    conv_lhs => rw [← Nat.ofDigits_digits b n]
    rw [hrep, ofDigits_rep, ← hrep]
  have hlt : n % b < b := Nat.mod_lt _ (by omega)
  refine ⟨b, (Nat.digits b n).length, n % b, by omega, ?_, ?_, hlt, by omega, hn⟩
  · by_contra hc
    have : (Nat.digits b n).length = 0 ∨ (Nat.digits b n).length = 1 := by omega
    rcases this with h0 | h0
    · rw [h0] at hn; simp at hn; omega
    · rw [h0] at hn; simp at hn; omega
  · by_contra hc
    have : n % b = 0 := by omega
    rw [this] at hn; omega


lemma prime_sq_braz (p : ℕ) (hp : p.Prime) (h : Braz (p ^ 2)) : p = 11 := by
  obtain ⟨b, k, d, hb, hk, hd1, hdb, hbn, hn⟩ := braz_rep _ h
  have hR2 : 1 + b ≤ ∑ i ∈ range k, b ^ i := by
    have : ∑ i ∈ range 2, b ^ i ≤ ∑ i ∈ range k, b ^ i :=
      Finset.sum_le_sum_of_subset (Finset.range_mono hk)
    simpa [Finset.sum_range_succ] using this
  have hdd : d ∣ p ^ 2 := ⟨_, hn⟩
  obtain ⟨i, hi, hi'⟩ := (Nat.dvd_prime_pow hp).1 hdd
  interval_cases i
  · have hd : d = 1 := by simpa using hi'
    subst hd
    exact sq_rep p b k hp hb hk (by omega) hbn
  · exfalso
    have hdp : d = p := by simpa using hi'
    rw [hdp] at hn hdb
    have : p * ∑ i ∈ range k, b ^ i = p * p := by rw [← pow_two, hn]
    have := Nat.eq_of_mul_eq_mul_left hp.pos this
    omega
  · exfalso
    have hdp : d = p ^ 2 := by simpa using hi'
    rw [hdp] at hn
    have : p ^ 2 * ∑ i ∈ range k, b ^ i = p ^ 2 * 1 := by rw [← hn]; ring
    have := Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos 2) this
    omega

lemma comp_braz (m : ℕ) (hm : 2 ≤ m) (hnp : ¬ m.Prime) : Braz (m * m) := by
  obtain ⟨x, hx, hx2, hx3⟩ := Nat.exists_dvd_of_not_prime2 hm hnp
  obtain ⟨y, hy⟩ := hx
  have hy2 : 2 ≤ y := by
    by_contra hc
    have : y ≤ 1 := by omega
    interval_cases y <;> omega
  subst hy
  obtain ⟨B, hB⟩ : ∃ B, B + 1 = x * y ^ 2 := ⟨x * y ^ 2 - 1, by
    have : 1 ≤ x * y ^ 2 := Nat.one_le_iff_ne_zero.2 (by positivity)
    omega⟩
  have hB2 : 4 * x ≤ x * y ^ 2 := by nlinarith
  have hn : x * y * (x * y) = x + B * x := by nlinarith
  have hxB : x < B := by omega
  refine ⟨B, by omega, ?_, ?_⟩
  · have : 2 * B ≤ B * x := by nlinarith
    rw [hn]; omega
  · rw [hn, Nat.digits_add B (by omega) x x hxB (Or.inl (by omega)),
      Nat.digits_of_lt B x (by omega) hxB]
    have : (x + B * x) % B = x := by
      rw [Nat.add_mul_mod_self_left]; exact Nat.mod_eq_of_lt hxB
    intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rw [this]; rcases he with rfl | rfl <;> rfl

lemma braz_121 : Braz 121 := by
  refine ⟨3, by norm_num, by norm_num, ?_⟩
  norm_num

lemma braz_of_isBrazilian (n : ℕ) (h : OMA.S_oeis_a253261.IsBrazilian n) : Braz n := by
  obtain ⟨b, hb1, hb2, d, hd⟩ := h
  refine ⟨b, hb1, hb2, ?_⟩
  have hn : 0 < n := by omega
  have hmem : n % b ∈ Nat.digits b n := by
    rw [Nat.digits_def' hb1 hn]; exact List.mem_cons_self
  have hdm : n % b = d := hd _ hmem
  intro x hx
  rw [hd x hx, hdm]

lemma isBrazilian_of_braz (n : ℕ) (h : Braz n) : OMA.S_oeis_a253261.IsBrazilian n := by
  obtain ⟨b, hb1, hb2, hd⟩ := h
  exact ⟨b, hb1, hb2, n % b, hd⟩

end OMA.A253261

theorem OMA.root : type_of% @OMA.S_oeis_a253261.main := by
  intro m hm
  constructor
  · intro h
    have hB := OMA.A253261.braz_of_isBrazilian _ h
    have hm2 : 2 ≤ m := by
      obtain ⟨b, hb1, hb2, _⟩ := hB
      by_contra hc
      have : m ≤ 1 := by omega
      interval_cases m <;> simp at hb2
    by_cases hp : m.Prime
    · right
      exact OMA.A253261.prime_sq_braz m hp hB
    · left
      exact ⟨by omega, hp⟩
  · rintro (⟨h1, hp⟩ | rfl)
    · have hm0 : m ≠ 0 := by
        rintro rfl; exact absurd hm (by decide)
      have hm2 : 2 ≤ m := by omega
      apply OMA.A253261.isBrazilian_of_braz
      rw [pow_two]
      exact OMA.A253261.comp_braz m hm2 hp
    · exact OMA.A253261.isBrazilian_of_braz _ OMA.A253261.braz_121

theorem OMA.solution : OMA.R_oeis_a253261_R1.H1 := by
  intro p b hp hodd hb1 hb2 hdig
  have hbraz : OMA.S_oeis_a253261.IsBrazilian (p ^ 2) := ⟨b, hb1, hb2, 1, hdig⟩
  rcases (OMA.root p hodd).mp hbraz with ⟨_, hnp⟩ | h11
  · exact (hnp hp).elim
  · exact h11
