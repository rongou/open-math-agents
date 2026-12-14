import OMAReductions.R_mo_24431_R1

namespace OMA.P_mo_24431

open OMA.S_mo_24431 Finset

/-- Over one full period `p`, a sum vanishes if the summand changes sign under `w ↦ u w`,
where `u² ≡ 1 (mod p)`. -/
theorem period_sum_zero (T : ℤ → ℂ) (p : ℕ) (hp : 0 < p) (u : ℤ)
    (hper : ∀ w k : ℤ, T (w + p * k) = T w) (hu : (p : ℤ) ∣ u * u - 1)
    (hneg : ∀ w, T (u * w) = -T w) : ∑ n ∈ range p, T n = 0 := by
  have hp' : (0 : ℤ) < p := by exact_mod_cast hp
  have hmod : ∀ w : ℤ, T (w % p) = T w := fun w => by
    have := hper (w % p) (w / p)
    rw [Int.emod_add_mul_ediv] at this
    exact this.symm
  let φ : ℕ → ℕ := fun n => ((u * n) % p).toNat
  have hφ : ∀ n : ℕ, (φ n : ℤ) = (u * n) % p := fun n =>
    Int.toNat_of_nonneg (Int.emod_nonneg _ hp'.ne')
  refine sum_involution (fun n _ => φ n) ?_ ?_ ?_ ?_
  · intro n _
    rw [hφ, hmod, hneg]
    ring
  · intro n _ hn heq
    apply hn
    have h1 : T (φ n) = -T n := by rw [hφ, hmod, hneg]
    rw [heq] at h1
    linear_combination h1 / 2
  · intro n _
    rw [mem_range]
    have := Int.emod_lt_of_pos (u * n) hp'
    have h := hφ n
    omega
  · intro n hn
    rw [mem_range] at hn
    have key : ((φ (φ n) : ℕ) : ℤ) = n := by
      rw [hφ, hφ]
      obtain ⟨c, hc⟩ := hu
      rw [Int.mul_emod, Int.emod_emod_of_dvd _ dvd_rfl, ← Int.mul_emod,
        show u * (u * (n : ℤ)) = n + p * (c * n) by linear_combination (n : ℤ) * hc,
        Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
    exact_mod_cast key

/-- A sum over `q` full periods vanishes. -/
theorem blocks (T : ℤ → ℂ) (p : ℕ) (hper : ∀ w k : ℤ, T (w + p * k) = T w)
    (hS : ∑ n ∈ range p, T n = 0) (q : ℕ) : ∑ n ∈ range (p * q), T n = 0 := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.mul_succ, sum_range_add, ih, zero_add]
    rw [← hS]
    refine sum_congr rfl fun x _ => ?_
    have := hper x q
    push_cast
    rw [← this]
    ring_nf

/-- Rewrite a sum over `0 ≤ w ≤ K` as a sum over `range (K.toNat + 1)`. -/
theorem Icc_sum (f : ℤ → ℂ) (K : ℤ) (hK : 0 ≤ K) :
    ∑ w ∈ Icc (0 : ℤ) K, f w = ∑ n ∈ range (K.toNat + 1), f n := by
  rw [Int.Icc_eq_finset_map, sum_map]
  have : (K + 1 - 0).toNat = K.toNat + 1 := by omega
  rw [this]
  simp

theorem bezout {r s : ℤ} (h : Int.gcd r s = 1) : ∃ x y : ℤ, r * x + s * y = 1 :=
  ⟨Int.gcdA r s, Int.gcdB r s, by rw [← Int.gcd_eq_gcd_ab, h]; rfl⟩

theorem sign_zpow (b m : ℤ) : (-1 : ℂ) ^ (b + 2 * m) = (-1 : ℂ) ^ b := by
  rw [zpow_add₀ (by norm_num), zpow_mul]
  norm_num

theorem exp_shift (z : ℂ) (m : ℤ) : Complex.exp (z + m * (2 * Real.pi * Complex.I)) = Complex.exp z := by
  rw [Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

theorem sin_zero_of_dvd (s w : ℤ) (hs : s ≠ 0) (h : s ∣ w) : Real.sin (Real.pi * w / s) = 0 := by
  obtain ⟨c, rfl⟩ := h
  have hs' : (s : ℝ) ≠ 0 := by exact_mod_cast hs
  rw [show Real.pi * ((s * c : ℤ) : ℝ) / s = (c : ℝ) * Real.pi by push_cast; field_simp]
  exact Real.sin_int_mul_pi c

/-- For a summand that is even and `2h`-periodic and vanishes at `0` and `h`, sums over `m`
half periods vanish once the full-period sum does. -/
theorem half_blocks (T : ℤ → ℂ) (h : ℕ) (hper : ∀ w k : ℤ, T (w + ((2 * h : ℕ) : ℤ) * k) = T w)
    (hS : ∑ n ∈ range (2 * h), T n = 0) (heven : ∀ w, T (-w) = T w) (h0 : T 0 = 0)
    (hh : T h = 0) (m : ℕ) : ∑ n ∈ range (h * m), T n = 0 := by
  have split : ∑ n ∈ range (2 * h), T n =
      ∑ n ∈ range h, T n + ∑ x ∈ range h, T ((h + x : ℕ) : ℤ) := by
    rw [two_mul, sum_range_add]
  have hrefl : ∑ x ∈ range h, T ((h + x : ℕ) : ℤ) = ∑ n ∈ range h, T n := by
    rw [← sum_range_reflect]
    have hj : ∀ j ∈ range h, T ((h + (h - 1 - j) : ℕ) : ℤ) = T ((j + 1 : ℕ) : ℤ) := by
      intro j hj
      rw [mem_range] at hj
      have e : ((h + (h - 1 - j) : ℕ) : ℤ) = -((j + 1 : ℕ) : ℤ) + ((2 * h : ℕ) : ℤ) * 1 := by
        push_cast
        omega
      rw [e, hper, heven]
    rw [sum_congr rfl hj]
    have e1 := sum_range_succ' (fun n : ℕ => T n) h
    have e2 := sum_range_succ (fun n : ℕ => T n) h
    simp only [Nat.cast_zero] at e1
    rw [h0, add_zero] at e1
    rw [hh, add_zero] at e2
    rw [← e1, e2]
  have hH : ∑ n ∈ range h, T n = 0 := by
    have := hS
    rw [split, hrefl] at this
    linear_combination this / 2
  have hH2 : ∑ x ∈ range h, T ((h + x : ℕ) : ℤ) = 0 := by rw [hrefl, hH]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, sum_range_add, ih, zero_add]
    rcases Nat.even_or_odd m with ⟨q, hq⟩ | ⟨q, hq⟩
    · rw [← hH]
      refine sum_congr rfl fun x _ => ?_
      have e : ((h * m + x : ℕ) : ℤ) = (x : ℤ) + ((2 * h : ℕ) : ℤ) * q := by
        subst hq; push_cast; ring
      rw [e, hper]
    · rw [← hH2]
      refine sum_congr rfl fun x _ => ?_
      have e : ((h * m + x : ℕ) : ℤ) = ((h + x : ℕ) : ℤ) + ((2 * h : ℕ) : ℤ) * q := by
        subst hq; push_cast; ring
      rw [e, hper]

theorem neg_one_zpow_neg' (n : ℤ) : (-1 : ℂ) ^ (-n) = (-1 : ℂ) ^ n := by
  rw [zpow_neg, ← inv_zpow, inv_neg_one]

/-- The summand of `F`. -/
noncomputable def TF (r s N b : ℤ) (w : ℤ) : ℂ :=
  (-1 : ℂ) ^ (b * w) * (Real.sin (Real.pi * w / s) : ℂ) *
    Complex.exp (Real.pi * Complex.I * (w : ℂ) ^ 2 * N / (2 * r * s))

/-- The summand of `G`. -/
noncomputable def TG (r s N b : ℤ) (w : ℤ) : ℂ :=
  (-1 : ℂ) ^ (b * w) * (Real.sin (Real.pi * w / r) : ℂ) * (Real.sin (Real.pi * w / s) : ℂ) *
    Complex.exp (Real.pi * Complex.I * (w : ℂ) ^ 2 * N / (2 * r * s))

theorem exp_per (r s N w k : ℤ) (hr : r ≠ 0) (hs : s ≠ 0) :
    Complex.exp (Real.pi * Complex.I * ((w + 2 * r * s * k : ℤ) : ℂ) ^ 2 * N / (2 * r * s)) =
      Complex.exp (Real.pi * Complex.I * (w : ℂ) ^ 2 * N / (2 * r * s)) := by
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr
  have hs' : (s : ℂ) ≠ 0 := by exact_mod_cast hs
  conv_rhs => rw [← exp_shift _ (N * (k * w + r * s * k ^ 2))]
  congr 1
  push_cast
  field_simp
  ring

theorem exp_inv (r s N w u c : ℤ) (hr : r ≠ 0) (hs : s ≠ 0) (hu : u * u = 1 + 4 * r * s * c) :
    Complex.exp (Real.pi * Complex.I * ((u * w : ℤ) : ℂ) ^ 2 * N / (2 * r * s)) =
      Complex.exp (Real.pi * Complex.I * (w : ℂ) ^ 2 * N / (2 * r * s)) := by
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr
  have hs' : (s : ℂ) ≠ 0 := by exact_mod_cast hs
  have hu' : (u : ℂ) * u = 1 + 4 * r * s * c := by exact_mod_cast hu
  conv_rhs => rw [← exp_shift _ (N * c * w ^ 2)]
  congr 1
  push_cast
  rw [mul_pow, sq (u : ℂ), hu']
  field_simp
  ring

theorem sin_shift (d w m : ℤ) (hd : d ≠ 0) :
    Real.sin (Real.pi * ((w + 2 * d * m : ℤ) : ℝ) / d) = Real.sin (Real.pi * w / d) := by
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd
  rw [← Real.sin_add_int_mul_two_pi (Real.pi * w / d) m]
  congr 1
  push_cast
  field_simp

theorem sin_flip (d w m : ℤ) (hd : d ≠ 0) :
    Real.sin (Real.pi * ((-w + 2 * d * m : ℤ) : ℝ) / d) = -Real.sin (Real.pi * w / d) := by
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd
  rw [← Real.sin_neg, ← Real.sin_add_int_mul_two_pi (-(Real.pi * w / d)) m]
  congr 1
  push_cast
  field_simp

theorem TF_per (r s N b w k : ℤ) (hr : r ≠ 0) (hs : s ≠ 0) :
    TF r s N b (w + 2 * r * s * k) = TF r s N b w := by
  unfold TF
  rw [show b * (w + 2 * r * s * k) = b * w + 2 * (b * r * s * k) by ring, sign_zpow,
    exp_per r s N w k hr hs]
  have := sin_shift s w (r * k) hs
  rw [show w + 2 * s * (r * k) = w + 2 * r * s * k by ring] at this
  rw [this]

theorem TG_per (r s N b w k : ℤ) (hr : r ≠ 0) (hs : s ≠ 0) :
    TG r s N b (w + 2 * r * s * k) = TG r s N b w := by
  unfold TG
  rw [show b * (w + 2 * r * s * k) = b * w + 2 * (b * r * s * k) by ring, sign_zpow,
    exp_per r s N w k hr hs]
  have h1 := sin_shift s w (r * k) hs
  rw [show w + 2 * s * (r * k) = w + 2 * r * s * k by ring] at h1
  have h2 := sin_shift r w (s * k) hr
  rw [show w + 2 * r * (s * k) = w + 2 * r * s * k by ring] at h2
  rw [h1, h2]

theorem TF_inv (r s N b w u m1 m2 : ℤ) (hr : r ≠ 0) (hs : s ≠ 0) (h1 : u = 1 + 2 * r * m1)
    (h2 : u = -1 + 2 * s * m2) : TF r s N b (u * w) = -TF r s N b w := by
  have hu3 : u * u = 1 + 4 * r * s * (m1 * m2) := by
    linear_combination (u + 1) * h1 + (2 * r * m1) * h2
  unfold TF
  rw [show b * (u * w) = b * w + 2 * (b * r * m1 * w) by rw [h1]; ring, sign_zpow,
    exp_inv r s N w u (m1 * m2) hr hs hu3]
  have := sin_flip s w (m2 * w) hs
  rw [show -w + 2 * s * (m2 * w) = u * w by rw [h2]; ring] at this
  rw [this]
  push_cast
  ring

theorem TG_inv (r s N b w u m1 m2 : ℤ) (hr : r ≠ 0) (hs : s ≠ 0) (h1 : u = 1 + 2 * s * m2)
    (h2 : u = -1 + 2 * r * m1) : TG r s N b (u * w) = -TG r s N b w := by
  have hu3 : u * u = 1 + 4 * r * s * (m1 * m2) := by
    linear_combination (u + 1) * h1 + (2 * s * m2) * h2
  unfold TG
  rw [show b * (u * w) = b * w + 2 * (b * s * m2 * w) by rw [h1]; ring, sign_zpow,
    exp_inv r s N w u (m1 * m2) hr hs hu3]
  have e1 := sin_flip r w (m1 * w) hr
  rw [show -w + 2 * r * (m1 * w) = u * w by rw [h2]; ring] at e1
  have e2 := sin_shift s w (m2 * w) hs
  rw [show w + 2 * s * (m2 * w) = u * w by rw [h1]; ring] at e2
  rw [e1, e2]
  push_cast
  ring

theorem TG_even (r s N b w : ℤ) : TG r s N b (-w) = TG r s N b w := by
  unfold TG
  rw [show b * -w = -(b * w) by ring, neg_one_zpow_neg']
  simp only [Int.cast_neg, neg_sq, mul_neg, neg_div, Real.sin_neg, Complex.ofReal_neg]
  ring

theorem TF_zero (r s N b w : ℤ) (hs : s ≠ 0) (h : s ∣ w) : TF r s N b w = 0 := by
  unfold TF
  rw [sin_zero_of_dvd s w hs h]
  simp

theorem TG_zero (r s N b w : ℤ) (hs : s ≠ 0) (h : s ∣ w) : TG r s N b w = 0 := by
  unfold TG
  rw [sin_zero_of_dvd s w hs h]
  simp

theorem per_abs (T : ℤ → ℂ) (r s : ℤ) (hT : ∀ w k : ℤ, T (w + 2 * r * s * k) = T w) :
    ∀ w k : ℤ, T (w + ((2 * (r * s).natAbs : ℕ) : ℤ) * k) = T w := by
  intro w k
  rcases abs_choice (r * s) with h | h
  · rw [show ((2 * (r * s).natAbs : ℕ) : ℤ) * k = 2 * r * s * k by
      push_cast; rw [h]; ring, hT]
  · rw [show ((2 * (r * s).natAbs : ℕ) : ℤ) * k = 2 * r * s * (-k) by
      push_cast; rw [h]; ring, hT]

theorem dvd_u (r s c : ℤ) (u : ℤ) (hu3 : u * u = 1 + 4 * r * s * c) :
    ((2 * (r * s).natAbs : ℕ) : ℤ) ∣ u * u - 1 := by
  rw [show u * u - 1 = 2 * (r * s) * (2 * c) by rw [hu3]; ring]
  push_cast
  exact dvd_mul_of_dvd_left (mul_dvd_mul_left 2 ((abs_dvd (r * s) (r * s)).mpr dvd_rfl)) _

theorem s_dvd_abs (r s : ℤ) : s ∣ ((r * s).natAbs : ℤ) := by
  rw [Int.natCast_natAbs]
  exact (dvd_abs s (r * s)).mpr (dvd_mul_left s r)

end OMA.P_mo_24431

open OMA.P_mo_24431 in
theorem S6Wrap_mo_24431.rootMain : type_of% @OMA.S_mo_24431.main := by
  refine ⟨fun r s N a b hr hs hg ha => ?_, fun r s N a b hr hs hg => ?_⟩
  · obtain ⟨c, hc⟩ := ha
    obtain ⟨x, y, hb⟩ := bezout hg
    change ∑ w ∈ Finset.Icc (0 : ℤ) (r * s * a), TF r s N b w = 0
    by_cases hK : 0 ≤ r * s * a
    · have hp : 0 < 2 * (r * s).natAbs := by
        have := Int.natAbs_pos.mpr (mul_ne_zero hr hs)
        omega
      have hper := per_abs (TF r s N b) r s (fun w k => TF_per r s N b w k hr hs)
      have h1 : 1 - 2 * r * x = 1 + 2 * r * (-x) := by ring
      have h2 : 1 - 2 * r * x = -1 + 2 * s * y := by linear_combination (-2) * hb
      have hu3 : (1 - 2 * r * x) * (1 - 2 * r * x) = 1 + 4 * r * s * (-x * y) := by
        linear_combination (1 - 2 * r * x + 1) * h1 + (2 * r * (-x)) * h2
      have hS := period_sum_zero (TF r s N b) _ hp (1 - 2 * r * x) hper (dvd_u r s _ _ hu3)
        (fun w => TF_inv r s N b w _ (-x) y hr hs h1 h2)
      have hT : (r * s * a).toNat = 2 * (r * s).natAbs * c.natAbs := by
        have e : (((r * s * a).toNat : ℕ) : ℤ) = ((2 * (r * s).natAbs * c.natAbs : ℕ) : ℤ) := by
          rw [Int.toNat_of_nonneg hK]
          push_cast
          rw [← abs_of_nonneg hK, hc, show r * s * (c + c) = 2 * r * s * c by ring]
          simp only [abs_mul, abs_two]
          ring
        exact_mod_cast e
      rw [Icc_sum _ _ hK, hT, Finset.sum_range_succ, blocks _ _ hper hS, zero_add]
      apply TF_zero r s N b _ hs
      push_cast
      exact Dvd.dvd.mul_right (Dvd.dvd.mul_left ((dvd_abs s (r * s)).mpr (dvd_mul_left s r)) 2) _
    · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
  · obtain ⟨x, y, hb⟩ := bezout hg
    change ∑ w ∈ Finset.Icc (0 : ℤ) (r * s * a), TG r s N b w = 0
    by_cases hK : 0 ≤ r * s * a
    · have hp : 0 < 2 * (r * s).natAbs := by
        have := Int.natAbs_pos.mpr (mul_ne_zero hr hs)
        omega
      have hper := per_abs (TG r s N b) r s (fun w k => TG_per r s N b w k hr hs)
      have h1 : 1 - 2 * s * y = 1 + 2 * s * (-y) := by ring
      have h2 : 1 - 2 * s * y = -1 + 2 * r * x := by linear_combination (-2) * hb
      have hu3 : (1 - 2 * s * y) * (1 - 2 * s * y) = 1 + 4 * r * s * (x * -y) := by
        linear_combination (1 - 2 * s * y + 1) * h1 + (2 * s * (-y)) * h2
      have hS := period_sum_zero (TG r s N b) _ hp (1 - 2 * s * y) hper (dvd_u r s _ _ hu3)
        (fun w => TG_inv r s N b w _ x (-y) hr hs h1 h2)
      have hT : (r * s * a).toNat = (r * s).natAbs * a.natAbs := by
        have e : (((r * s * a).toNat : ℕ) : ℤ) = (((r * s).natAbs * a.natAbs : ℕ) : ℤ) := by
          rw [Int.toNat_of_nonneg hK]
          push_cast
          rw [← abs_of_nonneg hK, abs_mul]
        exact_mod_cast e
      have hh : TG r s N b ((r * s).natAbs : ℤ) = 0 := TG_zero r s N b _ hs (s_dvd_abs r s)
      rw [Icc_sum _ _ hK, hT, Finset.sum_range_succ,
        half_blocks (TG r s N b) _ hper hS (TG_even r s N b) (TG_zero r s N b 0 hs (dvd_zero s)) hh,
        zero_add]
      apply TG_zero r s N b _ hs
      push_cast
      exact Dvd.dvd.mul_right ((dvd_abs s (r * s)).mpr (dvd_mul_left s r)) _
    · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]

theorem OMA.solution : OMA.R_mo_24431_R1.H1 := by
  obtain ⟨h1, h2⟩ := S6Wrap_mo_24431.rootMain
  exact h1
