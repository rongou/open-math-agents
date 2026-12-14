import OMAStatements.S_mo_180218
import Mathlib

open Filter MeasureTheory

namespace OMA.Aux180218


noncomputable def F (θ φ : ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range n,
    Real.log ‖Complex.exp ((2 * Real.pi * ((k : ℝ) * θ + φ) : ℝ) * Complex.I) - 1‖

noncomputable def ex (x : ℝ) : ℂ := Complex.exp ((2 * Real.pi * x : ℝ) * Complex.I)

def ex_add (x y : ℝ) : ex (x + y) = ex x * ex y := by
  unfold ex; rw [← Complex.exp_add]; congr 1; push_cast; ring

def ex_int (n : ℤ) : ex n = 1 := by
  unfold ex
  rw [show (((2 * Real.pi * (n : ℝ) : ℝ)) : ℂ) * Complex.I = n * (2 * Real.pi * Complex.I) by
    push_cast; ring]
  exact Complex.exp_int_mul_two_pi_mul_I n

def ex_nat_mul (n : ℕ) (x : ℝ) : ex (n * x) = ex x ^ n := by
  unfold ex; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring

def norm_ex (x : ℝ) : ‖ex x‖ = 1 := Complex.norm_exp_ofReal_mul_I _

def norm_ex_sub_one (x : ℝ) : ‖ex x - 1‖ = 2 * |Real.sin (Real.pi * x)| := by
  have h := Complex.norm_exp_I_mul_ofReal_sub_one (2 * Real.pi * x)
  have : ex x = Complex.exp (Complex.I * ((2 * Real.pi * x : ℝ) : ℂ)) := by
    unfold ex; rw [mul_comm]
  rw [this, h, Real.norm_eq_abs, abs_mul, abs_two]
  congr 2; ring

def norm_ex_sub_ex (u y : ℝ) : ‖ex u - ex y‖ ≤ 2 * Real.pi * |u - y| := by
  have h1 : ex u = ex y * ex (u - y) := by rw [← ex_add]; congr 1; ring
  rw [h1, show ex y * ex (u - y) - ex y = ex y * (ex (u - y) - 1) by ring, norm_mul, norm_ex,
    one_mul, norm_ex_sub_one]
  have := Real.abs_sin_le_abs (x := Real.pi * (u - y))
  rw [abs_mul, abs_of_pos Real.pi_pos] at this
  linarith

def lower_ex (n : ℤ) (v : ℝ) (h0 : 0 ≤ v) (h1 : v ≤ 1) :
    4 * min v (1 - v) ≤ ‖ex (n + v) - 1‖ := by
  rw [ex_add, ex_int, one_mul, norm_ex_sub_one]
  rcases le_total v (1 / 2) with hv | hv
  · have := Real.mul_le_sin (x := Real.pi * v) (by positivity) (by nlinarith [Real.pi_pos])
    have e : 2 / Real.pi * (Real.pi * v) = 2 * v := by field_simp
    rw [e] at this
    have := min_le_left v (1 - v)
    rw [abs_of_nonneg (by linarith)]
    linarith
  · have := Real.mul_le_sin (x := Real.pi * (1 - v)) (by nlinarith [Real.pi_pos])
      (by nlinarith [Real.pi_pos])
    have e : 2 / Real.pi * (Real.pi * (1 - v)) = 2 * (1 - v) := by field_simp
    rw [e, show Real.pi * (1 - v) = Real.pi - Real.pi * v by ring, Real.sin_pi_sub] at this
    have := min_le_right v (1 - v)
    rw [abs_of_nonneg (by linarith)]
    linarith

def lattice_ex (n : ℤ) (z : ℝ) (h0 : 1 / 4 ≤ z) (h1 : z ≤ 3 / 4) :
    Real.log 2 / 2 ≤ Real.log ‖ex (n + z) - 1‖ := by
  rw [ex_add, ex_int, one_mul, norm_ex_sub_one]
  have hc : Real.cos (2 * (Real.pi * z)) ≤ 0 :=
    Real.cos_nonpos_of_pi_div_two_le_of_le (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
  have hs := Real.sin_sq_eq_half_sub (Real.pi * z)
  have hA : 2 ≤ (2 * |Real.sin (Real.pi * z)|) ^ 2 := by
    rw [mul_pow, sq_abs, hs]; nlinarith
  have hApos : 0 < 2 * |Real.sin (Real.pi * z)| := by
    by_contra hh; push Not at hh
    have : 2 * |Real.sin (Real.pi * z)| = 0 := le_antisymm hh (by positivity)
    rw [this] at hA; norm_num at hA
  have := Real.log_le_log (by norm_num) hA
  rw [Real.log_pow] at this
  push_cast at this
  linarith

def log_pert {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : Real.log y - |y - x| / x ≤ Real.log x := by
  have h := Real.log_le_sub_one_of_pos (div_pos hy hx)
  rw [Real.log_div hy.ne' hx.ne'] at h
  have : y / x - 1 = (y - x) / x := by field_simp
  have h2 : (y - x) / x ≤ |y - x| / x := div_le_div_of_nonneg_right (le_abs_self _) hx.le
  linarith

/-- product identity -/
def prod_ident (q : ℕ) (hq : 0 < q) (ζ w : ℂ) (hζ : IsPrimitiveRoot ζ q) :
    ∏ r ∈ Finset.range q, ‖ζ ^ r * w - 1‖ = ‖w ^ q - 1‖ := by
  have h := congrArg (Polynomial.eval (1 : ℂ)) (X_pow_sub_C_eq_prod hζ hq (rfl : w ^ q = w ^ q))
  simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
    Polynomial.eval_prod, one_pow] at h
  rw [norm_sub_rev (w ^ q), h, norm_prod]
  exact Finset.prod_congr rfl (fun r _ => norm_sub_rev _ _)


def term_bound (q : ℕ) (hq : 2 ≤ q) (a : ℕ) (k : ℤ) (r : ℕ) (hr : r < q) (η c z : ℝ)
    (hη : 0 ≤ η) (hη8 : (q : ℝ) ^ 2 * η ≤ 1 / 8) (hz0 : 1 / 4 ≤ z) (hz1 : z ≤ 3 / 4)
    (hc : (q : ℝ) * c = k + z) (hB : 0 < ‖ex ((r : ℝ) * ((a : ℝ) / q) + c) - 1‖) :
    Real.log ‖ex ((r : ℝ) * ((a : ℝ) / q) + c) - 1‖
      - (Real.pi / 2) * ((q : ℝ) ^ 2 * η) /
        (min ((((r : ℤ) * a + k) % q : ℤ) : ℝ) ((q : ℝ) - 1 - ((((r : ℤ) * a + k) % q : ℤ) : ℝ)) + 1 / 8)
      ≤ Real.log ‖ex ((r : ℝ) * ((a : ℝ) / q) + c + r * η) - 1‖ := by
  set N : ℤ := (r : ℤ) * a + k with hNdef
  set jI : ℤ := N % q with hjI
  set n : ℤ := N / q with hn
  have hqpos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hqz : (q : ℤ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
  have hNe : N % q + q * (N / q) = N := Int.emod_add_mul_ediv N q
  have hNr : (jI : ℝ) + q * n = r * a + k := by
    have := congrArg (fun x : ℤ => (x : ℝ)) hNe
    simp only [hNdef] at this
    push_cast at this
    simpa [hjI, hn, hNdef] using this
  have hj0 : (0 : ℝ) ≤ jI := by exact_mod_cast Int.emod_nonneg N hqz
  have hj1 : (jI : ℝ) ≤ q - 1 := by
    have : jI < q := Int.emod_lt_of_pos N (by exact_mod_cast (by omega : 0 < q))
    have : jI ≤ (q : ℤ) - 1 := by omega
    exact_mod_cast this
  have hrq : (r : ℝ) ≤ q := by exact_mod_cast hr.le
  have hqr0 : 0 ≤ (q : ℝ) * r * η := by positivity
  have hqr1 : (q : ℝ) * r * η ≤ 1 / 8 := by
    have : (q : ℝ) * r * η ≤ (q : ℝ) ^ 2 * η := by
      have := mul_le_mul_of_nonneg_left hrq hqpos.le
      nlinarith
    linarith
  set v : ℝ := (jI + z + q * r * η) / q with hv
  have hqv : (q : ℝ) * v = jI + z + q * r * η := by rw [hv]; field_simp
  have hqa : (q : ℝ) * ((r : ℝ) * ((a : ℝ) / q)) = r * a := by field_simp
  have hu : (r : ℝ) * ((a : ℝ) / q) + c + r * η = (n : ℝ) + v := by
    have h3 : (q : ℝ) * ((r : ℝ) * ((a : ℝ) / q) + c + r * η - n - v) = 0 := by
      linear_combination hqa + hc - hqv - hNr
    rcases mul_eq_zero.mp h3 with h | h
    · exact absurd h hqpos.ne'
    · linarith
  set h : ℝ := min (jI : ℝ) ((q : ℝ) - 1 - jI) + 1 / 8 with hh
  have hh0 : 1 / 8 ≤ h := by
    rw [hh]; have := le_min hj0 (by linarith : (0 : ℝ) ≤ q - 1 - jI); linarith
  have hv0 : 0 ≤ v := by
    have : 0 ≤ (q : ℝ) * v := by rw [hqv]; linarith
    by_contra hneg; push Not at hneg; nlinarith
  have hv1 : v ≤ 1 := by
    have : (q : ℝ) * v ≤ q * 1 := by rw [hqv]; linarith
    exact le_of_mul_le_mul_left this hqpos
  have hmin : h / q ≤ min v (1 - v) := by
    rw [div_le_iff₀ hqpos]
    have e1 : (q : ℝ) * (1 - v) = q - (jI + z + q * r * η) := by rw [mul_sub, hqv]; ring
    rcases le_total v (1 - v) with hc' | hc'
    · rw [min_eq_left hc', mul_comm]; rw [hqv]
      have := min_le_left (jI : ℝ) ((q : ℝ) - 1 - jI); linarith
    · rw [min_eq_right hc', mul_comm, e1]
      have := min_le_right (jI : ℝ) ((q : ℝ) - 1 - jI); linarith
  have hA : 4 * (h / q) ≤ ‖ex ((r : ℝ) * ((a : ℝ) / q) + c + r * η) - 1‖ := by
    rw [hu]; have := lower_ex n v hv0 hv1; linarith
  have hhq : 0 < 4 * (h / q) := by positivity
  have hApos := lt_of_lt_of_le hhq hA
  have hpert := log_pert hApos hB
  have hdiff : |‖ex ((r : ℝ) * ((a : ℝ) / q) + c) - 1‖ - ‖ex ((r : ℝ) * ((a : ℝ) / q) + c + r * η) - 1‖|
      ≤ 2 * Real.pi * ((q : ℝ) * η) := by
    refine (abs_norm_sub_norm_le _ _).trans ?_
    rw [show ex ((r : ℝ) * ((a : ℝ) / q) + c) - 1 - (ex ((r : ℝ) * ((a : ℝ) / q) + c + r * η) - 1)
        = ex ((r : ℝ) * ((a : ℝ) / q) + c) - ex ((r : ℝ) * ((a : ℝ) / q) + c + r * η) by ring]
    refine (norm_ex_sub_ex _ _).trans ?_
    rw [show (r : ℝ) * ((a : ℝ) / q) + c - ((r : ℝ) * ((a : ℝ) / q) + c + r * η) = -(r * η) by ring,
      abs_neg, abs_of_nonneg (by positivity)]
    have : (r : ℝ) * η ≤ q * η := mul_le_mul_of_nonneg_right hrq hη
    have := Real.pi_pos
    nlinarith
  have hq2 : |‖ex ((r : ℝ) * ((a : ℝ) / q) + c) - 1‖ - ‖ex ((r : ℝ) * ((a : ℝ) / q) + c + r * η) - 1‖|
      / ‖ex ((r : ℝ) * ((a : ℝ) / q) + c + r * η) - 1‖ ≤ (Real.pi / 2) * ((q : ℝ) ^ 2 * η) / h := by
    have := div_le_div₀ (by positivity) hdiff hhq hA
    refine this.trans (le_of_eq ?_)
    field_simp
    ring
  linarith

def sum_h (q a : ℕ) (hq : 2 ≤ q) (hcop : Nat.Coprime a q) (k : ℤ) :
    ∑ r ∈ Finset.range q, 1 /
      (min ((((r : ℤ) * a + k) % q : ℤ) : ℝ) ((q : ℝ) - 1 - ((((r : ℤ) * a + k) % q : ℤ) : ℝ)) + 1 / 8)
      ≤ 16 * (1 + Real.log q) := by
  have hqz : (q : ℤ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
  set g : ℕ → ℝ := fun j => 1 / (min (j : ℝ) ((q : ℝ) - 1 - j) + 1 / 8) with hg
  set f : ℕ → ℕ := fun r => (((r : ℤ) * a + k) % q).toNat with hf
  have hfj : ∀ r, ((f r : ℕ) : ℝ) = ((((r : ℤ) * a + k) % q : ℤ) : ℝ) := by
    intro r
    have : (0 : ℤ) ≤ ((r : ℤ) * a + k) % q := Int.emod_nonneg _ hqz
    simp only [hf]
    exact_mod_cast Int.toNat_of_nonneg this
  have hlhs : ∑ r ∈ Finset.range q, 1 /
      (min ((((r : ℤ) * a + k) % q : ℤ) : ℝ) ((q : ℝ) - 1 - ((((r : ℤ) * a + k) % q : ℤ) : ℝ)) + 1 / 8)
      = ∑ r ∈ Finset.range q, g (f r) := by
    refine Finset.sum_congr rfl (fun r _ => ?_)
    simp only [hg, hfj]
  have hinj : Set.InjOn f (Finset.range q : Set ℕ) := by
    intro r hr r' hr' he
    simp only [Finset.coe_range, Set.mem_Iio] at hr hr'
    have h0 : (0 : ℤ) ≤ ((r : ℤ) * a + k) % q := Int.emod_nonneg _ hqz
    have h0' : (0 : ℤ) ≤ ((r' : ℤ) * a + k) % q := Int.emod_nonneg _ hqz
    have he' : ((r : ℤ) * a + k) % q = ((r' : ℤ) * a + k) % q := by
      have := congrArg (fun x : ℕ => (x : ℤ)) he
      simp only [hf, Int.toNat_of_nonneg h0, Int.toNat_of_nonneg h0'] at this
      exact this
    have hmod : Int.ModEq q ((r : ℤ) * a + k) ((r' : ℤ) * a + k) := he'
    have hmod2 := Int.ModEq.add_right_cancel' k hmod
    have hd : (q : ℤ) ∣ ((r' : ℤ) - r) * a := by
      have := Int.ModEq.dvd hmod2
      rw [show ((r' : ℤ) - r) * a = (r' : ℤ) * a - r * a by ring]; exact this
    have hcopZ : IsCoprime (q : ℤ) (a : ℤ) := (Nat.isCoprime_iff_coprime.mpr hcop).symm
    have hd2 : (q : ℤ) ∣ (r' : ℤ) - r := hcopZ.dvd_of_dvd_mul_right hd
    obtain ⟨m, hm⟩ := hd2
    have : m = 0 := by
      rcases lt_trichotomy m 0 with h | h | h
      · have : (q : ℤ) * m ≤ -q := by nlinarith
        omega
      · exact h
      · have : (q : ℤ) * m ≥ q := by nlinarith
        omega
    subst this
    omega
  have hsub : (Finset.range q).image f ⊆ Finset.range q := by
    intro x hx
    simp only [Finset.mem_image, Finset.mem_range] at hx ⊢
    obtain ⟨r, _, rfl⟩ := hx
    have h0 : (0 : ℤ) ≤ ((r : ℤ) * a + k) % q := Int.emod_nonneg _ hqz
    have h1 : ((r : ℤ) * a + k) % q < q := Int.emod_lt_of_pos _ (by exact_mod_cast (by omega : 0 < q))
    simp only [hf]; omega
  have hgnn : ∀ j ∈ Finset.range q, 0 ≤ g j := by
    intro j hj
    simp only [Finset.mem_range] at hj
    have : (j : ℝ) ≤ q - 1 := by
      have : j + 1 ≤ q := hj
      have : ((j + 1 : ℕ) : ℝ) ≤ q := by exact_mod_cast this
      push_cast at this; linarith
    have := le_min (Nat.cast_nonneg j : (0 : ℝ) ≤ j) (by linarith : (0 : ℝ) ≤ q - 1 - j)
    simp only [hg]; positivity
  rw [hlhs, ← Finset.sum_image hinj]
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun j hj _ => hgnn j hj)).trans ?_
  -- now bound Σ_{j<q} g j
  have hstep : ∀ j ∈ Finset.range q, g j ≤ 1 / ((j : ℝ) + 1 / 8) + 1 / (((q - 1 - j : ℕ) : ℝ) + 1 / 8) := by
    intro j hj
    simp only [Finset.mem_range] at hj
    have hc : (((q - 1 - j : ℕ) : ℝ)) = (q : ℝ) - 1 - j := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp
    rw [hc]
    have hjq : (j : ℝ) ≤ q - 1 := by
      have : ((j + 1 : ℕ) : ℝ) ≤ q := by exact_mod_cast hj
      push_cast at this; linarith
    have p1 : 0 < (j : ℝ) + 1 / 8 := by positivity
    have p2 : 0 < (q : ℝ) - 1 - j + 1 / 8 := by linarith
    simp only [hg]
    rcases le_total (j : ℝ) ((q : ℝ) - 1 - j) with hm | hm
    · rw [min_eq_left hm]; have : 0 ≤ 1 / ((q : ℝ) - 1 - j + 1 / 8) := by positivity
      linarith
    · rw [min_eq_right hm]; have : 0 ≤ 1 / ((j : ℝ) + 1 / 8) := by positivity
      linarith
  refine (Finset.sum_le_sum hstep).trans ?_
  rw [Finset.sum_add_distrib,
    Finset.sum_range_reflect (fun j => 1 / (((j : ℕ) : ℝ) + 1 / 8)) q]
  have hb : ∀ j ∈ Finset.range q, 1 / ((j : ℝ) + 1 / 8) ≤ 8 * (1 / ((j : ℝ) + 1)) := by
    intro j _
    have p1 : 0 < (j : ℝ) + 1 / 8 := by positivity
    rw [div_le_iff₀ p1]
    have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    rw [show 8 * (1 / ((j : ℝ) + 1)) * ((j : ℝ) + 1 / 8) = (8 * j + 1) / (j + 1) by field_simp]
    rw [le_div_iff₀ (by positivity)]; linarith
  have hH : ∑ j ∈ Finset.range q, (1 / ((j : ℝ) + 1)) = (harmonic q : ℝ) := by
    simp [harmonic, one_div]
  have hsum := Finset.sum_le_sum hb
  rw [← Finset.mul_sum, hH] at hsum
  have := harmonic_le_one_add_log q
  linarith

def block_one (q a t : ℕ) (hq : 2 ≤ q) (hcop : Nat.Coprime a q) (θ φ η : ℝ)
    (hθ : θ = (a : ℝ) / q + η) (hη : 0 ≤ η) (ht : (t : ℝ) * ((q : ℝ) ^ 2 * η) ≤ 1 / 4)
    (hη8 : (q : ℝ) ^ 2 * η ≤ 1 / 8) (k : ℤ) (hk1 : 1 / 4 ≤ (q : ℝ) * φ - k)
    (hk2 : (q : ℝ) * φ - k ≤ 1 / 2) :
    Real.log 2 / 2 - 32 * ((q : ℝ) ^ 2 * η) * (1 + Real.log q) ≤
      ∑ r ∈ Finset.range q, Real.log ‖Complex.exp
        ((2 * Real.pi * (((t * q + r : ℕ) : ℝ) * θ + φ) : ℝ) * Complex.I) - 1‖ := by
  have hqpos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  set c : ℝ := φ + t * q * η with hcdef
  set z : ℝ := (q : ℝ) * φ - k + t * ((q : ℝ) ^ 2 * η) with hzdef
  have hc : (q : ℝ) * c = k + z := by rw [hcdef, hzdef]; ring
  have ht0 : 0 ≤ (t : ℝ) * ((q : ℝ) ^ 2 * η) := by positivity
  have hz0 : 1 / 4 ≤ z := by linarith
  have hz1 : z ≤ 3 / 4 := by linarith
  -- rewrite summands
  have hpt : ∀ r : ℕ, Real.log ‖Complex.exp
        ((2 * Real.pi * (((t * q + r : ℕ) : ℝ) * θ + φ) : ℝ) * Complex.I) - 1‖
      = Real.log ‖ex ((r : ℝ) * ((a : ℝ) / q) + c + r * η) - 1‖ := by
    intro r
    have e1 : ((t * q + r : ℕ) : ℝ) * θ + φ = ((r : ℝ) * ((a : ℝ) / q) + c + r * η) + ((t * a : ℕ) : ℤ) := by
      rw [hθ, hcdef]; push_cast; field_simp; ring
    show Real.log ‖ex (((t * q + r : ℕ) : ℝ) * θ + φ) - 1‖ = _
    rw [e1, ex_add, ex_int, mul_one]
  simp_rw [hpt]
  -- lattice
  set ζ : ℂ := ex ((a : ℝ) / q) with hζ
  have hprim : IsPrimitiveRoot ζ q := by
    have := Complex.isPrimitiveRoot_exp_of_coprime a q (by omega) hcop
    convert this using 1
    rw [hζ]; unfold ex; congr 1; push_cast; ring
  have hlat : ∀ r : ℕ, ex ((r : ℝ) * ((a : ℝ) / q) + c) = ζ ^ r * ex c := by
    intro r; rw [ex_add, ex_nat_mul]
  have hprod : ∏ r ∈ Finset.range q, ‖ex ((r : ℝ) * ((a : ℝ) / q) + c) - 1‖ = ‖ex ((q : ℝ) * c) - 1‖ := by
    simp_rw [hlat]; rw [prod_ident q (by omega) ζ (ex c) hprim, ex_nat_mul]
  have hL : Real.log 2 / 2 ≤ Real.log ‖ex ((q : ℝ) * c) - 1‖ := by
    rw [hc]; exact lattice_ex k z hz0 hz1
  have hLpos : 0 < ‖ex ((q : ℝ) * c) - 1‖ := by
    by_contra hh; push Not at hh
    have : ‖ex ((q : ℝ) * c) - 1‖ = 0 := le_antisymm hh (norm_nonneg _)
    rw [this, Real.log_zero] at hL
    have := Real.log_pos (by norm_num : (1 : ℝ) < 2); linarith
  have hBpos : ∀ r ∈ Finset.range q, 0 < ‖ex ((r : ℝ) * ((a : ℝ) / q) + c) - 1‖ := by
    intro r hr
    rcases (norm_nonneg (ex ((r : ℝ) * ((a : ℝ) / q) + c) - 1)).lt_or_eq with h | h
    · exact h
    · exfalso
      have : ∏ r ∈ Finset.range q, ‖ex ((r : ℝ) * ((a : ℝ) / q) + c) - 1‖ = 0 :=
        Finset.prod_eq_zero hr h.symm
      rw [hprod] at this; linarith
  have hlogsum : ∑ r ∈ Finset.range q, Real.log ‖ex ((r : ℝ) * ((a : ℝ) / q) + c) - 1‖
      = Real.log ‖ex ((q : ℝ) * c) - 1‖ := by
    rw [← hprod, Real.log_prod (fun r hr => (hBpos r hr).ne')]
  have hterm : ∀ r ∈ Finset.range q,
      Real.log ‖ex ((r : ℝ) * ((a : ℝ) / q) + c) - 1‖
        - (Real.pi / 2) * ((q : ℝ) ^ 2 * η) * (1 /
          (min ((((r : ℤ) * a + k) % q : ℤ) : ℝ) ((q : ℝ) - 1 - ((((r : ℤ) * a + k) % q : ℤ) : ℝ)) + 1 / 8))
      ≤ Real.log ‖ex ((r : ℝ) * ((a : ℝ) / q) + c + r * η) - 1‖ := by
    intro r hr
    have := term_bound q hq a k r (Finset.mem_range.mp hr) η c z hη hη8 hz0 hz1 hc (hBpos r hr)
    rw [mul_one_div]; exact this
  have hsum := Finset.sum_le_sum hterm
  rw [Finset.sum_sub_distrib, hlogsum, ← Finset.mul_sum] at hsum
  have hs := sum_h q a hq hcop k
  have hβ : 0 ≤ (Real.pi / 2) * ((q : ℝ) ^ 2 * η) := by positivity
  have h1 := mul_le_mul_of_nonneg_left hs hβ
  have hlogq : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ q))
  have hpi := Real.pi_le_four
  have h2 : (Real.pi / 2) * ((q : ℝ) ^ 2 * η) * (16 * (1 + Real.log q))
      ≤ 32 * ((q : ℝ) ^ 2 * η) * (1 + Real.log q) := by
    have : 0 ≤ ((q : ℝ) ^ 2 * η) * (1 + Real.log q) := by positivity
    nlinarith
  linarith

def block (q a m : ℕ) (hq : 2 ≤ q) (hcop : Nat.Coprime a q) (θ φ η : ℝ)
    (hθ : θ = (a : ℝ) / q + η) (hη : 0 ≤ η) (hm : (m : ℝ) * ((q : ℝ) ^ 2 * η) ≤ 1 / 4)
    (hη8 : (q : ℝ) ^ 2 * η ≤ 1 / 8)
    (hφ : ∃ k : ℤ, 1 / 4 ≤ (q : ℝ) * φ - k ∧ (q : ℝ) * φ - k ≤ 1 / 2) :
    (m : ℝ) * (Real.log 2 / 2) - 32 * ((m : ℝ) * ((q : ℝ) ^ 2 * η)) * (1 + Real.log q)
      ≤ F θ φ (m * q) := by
  obtain ⟨k, hk1, hk2⟩ := hφ
  induction m with
  | zero => simp [F]
  | succ m ih =>
    have hβ : 0 ≤ (q : ℝ) ^ 2 * η := by positivity
    have hm' : (m : ℝ) * ((q : ℝ) ^ 2 * η) ≤ 1 / 4 := by push_cast at hm; nlinarith
    have hIH := ih hm'
    have hb := block_one q a m hq hcop θ φ η hθ hη hm' hη8 k hk1 hk2
    have hF : F θ φ ((m + 1) * q) = F θ φ (m * q) + ∑ r ∈ Finset.range q, Real.log ‖Complex.exp
        ((2 * Real.pi * (((m * q + r : ℕ) : ℝ) * θ + φ) : ℝ) * Complex.I) - 1‖ := by
      unfold F; rw [show (m + 1) * q = m * q + q by ring, Finset.sum_range_add]
    rw [hF]
    have e : ((m + 1 : ℕ) : ℝ) * (Real.log 2 / 2) - 32 * (((m + 1 : ℕ) : ℝ) * ((q : ℝ) ^ 2 * η)) *
        (1 + Real.log q) = ((m : ℝ) * (Real.log 2 / 2) - 32 * ((m : ℝ) * ((q : ℝ) ^ 2 * η)) *
        (1 + Real.log q)) + (Real.log 2 / 2 - 32 * ((q : ℝ) ^ 2 * η) * (1 + Real.log q)) := by
      push_cast; ring
    rw [e]; linarith


section MetricPart
open Finset


def ce_ineq {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    (A : ℕ → Set α) (hA : ∀ j, MeasurableSet (A j)) (s : Finset ℕ) (t : ℝ) :
    0 ≤ (∑ i ∈ s, ∑ k ∈ s, μ.real (A i ∩ A k)) - 2 * t * (∑ i ∈ s, μ.real (A i))
      + t ^ 2 * μ.real (⋃ i ∈ s, A i) := by
  set U := ⋃ i ∈ s, A i with hUdef
  have hU : MeasurableSet U := Finset.measurableSet_biUnion s (fun i _ => hA i)
  set f : α → ℝ := fun x => ∑ i ∈ s, (A i).indicator 1 x with hf
  set g : α → ℝ := U.indicator 1 with hg
  have hfg : ∀ x, f x * g x = f x := by
    intro x
    by_cases hx : x ∈ U
    · simp [g, Set.indicator_of_mem hx]
    · have : f x = 0 := by
        apply Finset.sum_eq_zero
        intro i hi
        apply Set.indicator_of_notMem
        intro hxi; exact hx (Set.mem_biUnion hi hxi)
      simp [this]
  have hgg : ∀ x, g x * g x = g x := by
    intro x; by_cases hx : x ∈ U <;> simp [g, hx]
  have hff : ∀ x, f x * f x = ∑ i ∈ s, ∑ k ∈ s, (A i ∩ A k).indicator (1 : α → ℝ) x := by
    intro x
    simp only [f, Finset.sum_mul_sum, Set.inter_indicator_one, Pi.mul_apply]
  have hpt : ∀ x, (f x - t * g x) ^ 2 = (∑ i ∈ s, ∑ k ∈ s, (A i ∩ A k).indicator (1 : α → ℝ) x)
      - 2 * t * (∑ i ∈ s, (A i).indicator (1 : α → ℝ) x) + t ^ 2 * U.indicator (1 : α → ℝ) x := by
    intro x
    have e : (f x - t * g x) ^ 2 = f x * f x - 2 * t * (f x * g x) + t ^ 2 * (g x * g x) := by ring
    rw [e, hff, hfg, hgg]
  have hint : 0 ≤ ∫ x, (f x - t * g x) ^ 2 ∂μ := integral_nonneg (fun x => sq_nonneg _)
  have hI : ∀ (B : Set α), MeasurableSet B → Integrable (B.indicator (1 : α → ℝ)) μ :=
    fun B hB => (integrable_const (1:ℝ)).indicator hB
  have hP : Integrable (fun x => ∑ i ∈ s, ∑ k ∈ s, (A i ∩ A k).indicator (1 : α → ℝ) x) μ :=
    integrable_finsetSum _ (fun i _ => integrable_finsetSum _
      (fun k _ => hI _ ((hA i).inter (hA k))))
  have hQ : Integrable (fun x => ∑ i ∈ s, (A i).indicator (1 : α → ℝ) x) μ :=
    integrable_finsetSum _ (fun i _ => hI _ (hA i))
  have e1 : ∫ x, (∑ i ∈ s, ∑ k ∈ s, (A i ∩ A k).indicator (1 : α → ℝ) x) ∂μ
      = ∑ i ∈ s, ∑ k ∈ s, μ.real (A i ∩ A k) := by
    rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _
      (fun k _ => hI _ ((hA i).inter (hA k))))]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [integral_finsetSum _ (fun k _ => hI _ ((hA i).inter (hA k)))]
    exact Finset.sum_congr rfl (fun k _ => integral_indicator_one ((hA i).inter (hA k)))
  have e2 : ∫ x, (∑ i ∈ s, (A i).indicator (1 : α → ℝ) x) ∂μ = ∑ i ∈ s, μ.real (A i) := by
    rw [integral_finsetSum _ (fun i _ => hI _ (hA i))]
    exact Finset.sum_congr rfl (fun i _ => integral_indicator_one (hA i))
  have e3 : ∫ x, U.indicator (1 : α → ℝ) x ∂μ = μ.real U := integral_indicator_one hU
  have hsplit : ∫ x, (f x - t * g x) ^ 2 ∂μ =
      (∫ x, (∑ i ∈ s, ∑ k ∈ s, (A i ∩ A k).indicator (1 : α → ℝ) x) ∂μ)
      - 2 * t * (∫ x, (∑ i ∈ s, (A i).indicator (1 : α → ℝ) x) ∂μ)
      + t ^ 2 * ∫ x, U.indicator (1 : α → ℝ) x ∂μ := by
    simp_rw [hpt]
    have hQ' : Integrable (fun x => 2 * t * ∑ i ∈ s, (A i).indicator (1 : α → ℝ) x) μ :=
      hQ.const_mul (2 * t)
    have hR' : Integrable (fun x => t ^ 2 * U.indicator (1 : α → ℝ) x) μ :=
      (hI U hU).const_mul (t ^ 2)
    have hPQ : Integrable (fun x => (∑ i ∈ s, ∑ k ∈ s, (A i ∩ A k).indicator (1 : α → ℝ) x)
        - 2 * t * ∑ i ∈ s, (A i).indicator (1 : α → ℝ) x) μ := hP.sub hQ'
    rw [integral_add hPQ hR', integral_sub hP hQ', integral_const_mul,
      integral_const_mul]
  rw [hsplit, e1, e2, e3] at hint
  exact hint

def ks {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    (A : ℕ → Set α) (hA : ∀ j, MeasurableSet (A j)) (C : ℝ) (hC : 0 < C)
    (hov : ∀ i k, i ≠ k → μ.real (A i ∩ A k) ≤ C * (μ.real (A i) * μ.real (A k)))
    (hdiv : ∀ J, ∃ K, 1 / C ≤ ∑ j ∈ Finset.Ico J K, μ.real (A j)) :
    ENNReal.ofReal (1 / (2 * C)) ≤ μ {x | ∃ᶠ j in atTop, x ∈ A j} := by
  have fin : ∀ s : Finset ℕ, 1 / C ≤ ∑ j ∈ s, μ.real (A j) →
      1 / (2 * C) ≤ μ.real (⋃ i ∈ s, A i) := by
    intro s hs
    set S := ∑ j ∈ s, μ.real (A j) with hSdef
    have hterm : ∀ i ∈ s, ∑ k ∈ s, μ.real (A i ∩ A k) ≤ μ.real (A i) + C * (μ.real (A i) * S) := by
      intro i hi
      calc ∑ k ∈ s, μ.real (A i ∩ A k)
          ≤ ∑ k ∈ s, ((if i = k then μ.real (A i) else 0) + C * (μ.real (A i) * μ.real (A k))) := by
            refine Finset.sum_le_sum (fun k _ => ?_)
            by_cases hik : i = k
            · subst hik
              simp only [Set.inter_self, if_true]
              have : 0 ≤ C * (μ.real (A i) * μ.real (A i)) := by positivity
              linarith
            · simp only [hik, if_false, zero_add]
              exact hov i k hik
        _ = μ.real (A i) + C * (μ.real (A i) * S) := by
            rw [Finset.sum_add_distrib, Finset.sum_ite_eq, if_pos hi, ← Finset.mul_sum,
              ← Finset.mul_sum]
    have hQ : (∑ i ∈ s, ∑ k ∈ s, μ.real (A i ∩ A k)) ≤ S + C * S ^ 2 := by
      calc (∑ i ∈ s, ∑ k ∈ s, μ.real (A i ∩ A k))
          ≤ ∑ i ∈ s, (μ.real (A i) + C * (μ.real (A i) * S)) := Finset.sum_le_sum hterm
        _ = S + C * S ^ 2 := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]; ring
    have h0 := ce_ineq μ A hA s (2 * C * S)
    rw [← hSdef] at h0
    have hS : 0 < S := lt_of_lt_of_le (by positivity) hs
    have hCS : 1 ≤ C * S := by
      have := mul_le_mul_of_nonneg_left hs hC.le
      rwa [mul_one_div_cancel hC.ne'] at this
    by_contra hu
    rw [not_le] at hu
    have hu2 : 2 * C * μ.real (⋃ i ∈ s, A i) < 1 := by
      have := mul_lt_mul_of_pos_left hu (by positivity : (0:ℝ) < 2 * C)
      rwa [mul_one_div_cancel (by positivity)] at this
    have hpos : 0 < 2 * C * S ^ 2 := by positivity
    have : (2 * C * S) ^ 2 * μ.real (⋃ i ∈ s, A i) < 2 * C * S ^ 2 := by
      have := mul_lt_mul_of_pos_left hu2 hpos
      nlinarith
    nlinarith
  -- infinite step
  have hset : {x | ∃ᶠ j in atTop, x ∈ A j} = ⋂ J : ℕ, ⋃ j : ℕ, ⋃ (_ : J ≤ j), A j := by
    ext x
    simp only [Set.mem_setOf_eq, Filter.frequently_atTop, Set.mem_iInter, Set.mem_iUnion,
      exists_prop]
  rw [hset]
  have hanti : Antitone (fun J : ℕ => ⋃ j : ℕ, ⋃ (_ : J ≤ j), A j) := by
    intro J J' hJ x hx
    simp only [Set.mem_iUnion, exists_prop] at hx ⊢
    obtain ⟨j, hj, hx⟩ := hx
    exact ⟨j, le_trans hJ hj, hx⟩
  rw [hanti.measure_iInter (fun J => (MeasurableSet.iUnion (fun j =>
      MeasurableSet.iUnion (fun _ => hA j))).nullMeasurableSet) ⟨0, measure_ne_top _ _⟩]
  refine le_iInf (fun J => ?_)
  obtain ⟨K, hK⟩ := hdiv J
  have h1 := fin _ hK
  calc ENNReal.ofReal (1 / (2 * C)) ≤ ENNReal.ofReal (μ.real (⋃ i ∈ Finset.Ico J K, A i)) :=
        ENNReal.ofReal_le_ofReal h1
    _ = μ (⋃ i ∈ Finset.Ico J K, A i) := by
        rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    _ ≤ μ (⋃ j : ℕ, ⋃ (_ : J ≤ j), A j) := by
        apply measure_mono
        intro x hx
        simp only [Set.mem_iUnion, Finset.mem_Ico, exists_prop] at hx ⊢
        obtain ⟨i, ⟨hi1, _⟩, hx⟩ := hx
        exact ⟨i, hi1, hx⟩


def sum_Ioc_id_two (N : ℕ) : (∑ n ∈ Ioc 0 N, n) * 2 = N * (N + 1) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Ioc_succ_top (Nat.zero_le n), add_mul, ih]
    ring

def sum_tot_div (N : ℕ) : ∑ n ∈ Ioc 0 N, n = ∑ d ∈ Ioc 0 N, Nat.totient d * (N / d) := by
  calc ∑ n ∈ Ioc 0 N, n = ∑ n ∈ Ioc 0 N, ∑ d ∈ n.divisors, Nat.totient d :=
        Finset.sum_congr rfl (fun n _ => (Nat.sum_totient n).symm)
    _ = ∑ d ∈ Ioc 0 N, ∑ n ∈ (Ioc 0 N).filter (fun n => d ∣ n), Nat.totient d := by
        apply Finset.sum_comm'
        intro n d
        simp only [Finset.mem_Ioc, Nat.mem_divisors, Finset.mem_filter]
        constructor
        · rintro ⟨⟨h0, hN⟩, hd, hn0⟩
          exact ⟨⟨⟨h0, hN⟩, hd⟩, Nat.pos_of_dvd_of_pos hd h0, le_trans (Nat.le_of_dvd h0 hd) hN⟩
        · rintro ⟨⟨⟨h0, hN⟩, hd⟩, _, _⟩
          exact ⟨⟨h0, hN⟩, hd, by omega⟩
    _ = ∑ d ∈ Ioc 0 N, Nat.totient d * (N / d) := by
        refine Finset.sum_congr rfl (fun d _ => ?_)
        rw [Finset.sum_const, Nat.Ioc_filter_dvd_card_eq_div, smul_eq_mul, mul_comm]

def tot_lower (N : ℕ) (hN : 0 < N) : ((N : ℝ) + 1) / 2 ≤ ∑ d ∈ Ioc 0 N, (Nat.totient d : ℝ) / d := by
  have h1 : ((N : ℝ) * (N + 1)) / 2 = ∑ d ∈ Ioc 0 N, (Nat.totient d : ℝ) * ((N / d : ℕ) : ℝ) := by
    have := congrArg (fun m : ℕ => (m : ℝ)) (sum_Ioc_id_two N)
    have h2 := congrArg (fun m : ℕ => (m : ℝ)) (sum_tot_div N)
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_sum, Nat.cast_ofNat] at this h2
    rw [← h2]; linarith
  have h3 : ∑ d ∈ Ioc 0 N, (Nat.totient d : ℝ) * ((N / d : ℕ) : ℝ)
      ≤ ∑ d ∈ Ioc 0 N, (Nat.totient d : ℝ) * ((N : ℝ) / d) := by
    refine Finset.sum_le_sum (fun d _ => ?_)
    exact mul_le_mul_of_nonneg_left Nat.cast_div_le (Nat.cast_nonneg _)
  have h4 : ∑ d ∈ Ioc 0 N, (Nat.totient d : ℝ) * ((N : ℝ) / d)
      = (N : ℝ) * ∑ d ∈ Ioc 0 N, (Nat.totient d : ℝ) / d := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun d _ => ?_); ring
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have : (N : ℝ) * (((N : ℝ) + 1) / 2) ≤ (N : ℝ) * ∑ d ∈ Ioc 0 N, (Nat.totient d : ℝ) / d := by
    rw [← h4]; linarith
  exact le_of_mul_le_mul_left this hNr

def tot_upper (N : ℕ) : ∑ d ∈ Ioc 0 N, (Nat.totient d : ℝ) / d ≤ N := by
  calc ∑ d ∈ Ioc 0 N, (Nat.totient d : ℝ) / d ≤ ∑ d ∈ Ioc 0 N, (1 : ℝ) := by
        refine Finset.sum_le_sum (fun d hd => ?_)
        have hd0 : (0 : ℝ) < d := by
          have := (Finset.mem_Ioc.1 hd).1; exact_mod_cast this
        rw [div_le_one hd0]; exact_mod_cast Nat.totient_le d
    _ = N := by simp

def tot_block (x : ℕ) (hx : 0 < x) : (x : ℝ) + 1 / 2 ≤ ∑ d ∈ Ioc x (4 * x), (Nat.totient d : ℝ) / d := by
  have h := Finset.sum_Ioc_consecutive (fun d => (Nat.totient d : ℝ) / d)
    (Nat.zero_le x) (by omega : x ≤ 4 * x)
  have h1 := tot_lower (4 * x) (by omega)
  have h2 := tot_upper x
  push_cast at h1
  linarith

/-- distinct fractions are separated -/
def frac_sep (a q b s : ℕ) (hq : 0 < q) (hs : 0 < s) (h : (a * s : ℤ) ≠ b * q) :
    1 / ((q : ℝ) * s) ≤ |(a : ℝ) / q - b / s| := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  have e : (a : ℝ) / q - b / s = (((a * s : ℤ) - b * q : ℤ) : ℝ) / (q * s) := by
    push_cast; field_simp
  rw [e, abs_div, abs_of_pos (by positivity : (0:ℝ) < q * s)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have : (1 : ℤ) ≤ |(a * s : ℤ) - b * q| := Int.one_le_abs (sub_ne_zero.2 h)
  have := (Int.cast_le (R := ℝ)).2 this
  push_cast at this ⊢
  exact this

def red_ne (a q b s : ℕ) (ha : Nat.Coprime a q) (hb : Nat.Coprime b s) (hne : q ≠ s) :
    (a * s : ℤ) ≠ b * q := by
  intro h
  have h' : a * s = b * q := by exact_mod_cast h
  have h1 : q ∣ s := by
    have : q ∣ a * s := ⟨b, by rw [h']; ring⟩
    exact (Nat.Coprime.dvd_of_dvd_mul_left (Nat.Coprime.symm ha) this)
  have h2 : s ∣ q := by
    have : s ∣ b * q := ⟨a, by rw [← h']; ring⟩
    exact (Nat.Coprime.dvd_of_dvd_mul_left (Nat.Coprime.symm hb) this)
  exact hne (Nat.dvd_antisymm h1 h2)

def red_ne' (a q b s : ℕ) (ha : Nat.Coprime a q) (hb : Nat.Coprime b s) (hne : (q, a) ≠ (s, b))
    (hq : 0 < q) : (a * s : ℤ) ≠ b * q := by
  by_cases hqs : q = s
  · subst hqs
    intro h
    have : a = b := by
      have h' : (a : ℤ) * q = b * q := h
      have := mul_right_cancel₀ (by exact_mod_cast hq.ne' : (q : ℤ) ≠ 0) h'
      exact_mod_cast this
    exact hne (by rw [this])
  · exact red_ne a q b s ha hb hqs

/-- counting lemma -/
def count_pairs (s b X D : ℕ) (hs : 0 < s) (hb : Nat.Coprime b s) (V : ℝ) (hV : 0 ≤ V)
    (G : Finset (ℕ × ℕ))
    (hG : ∀ p ∈ G, X < p.1 ∧ p.1 ≤ X + D ∧ ((p.2 * s : ℤ) ≠ b * p.1) ∧
      |((p.2 * s : ℤ) - b * p.1 : ℤ)| ≤ V) :
    (G.card : ℝ) ≤ 2 * V * ((D : ℝ) / s + 1) := by
  set n : ℕ := ⌊V⌋₊ with hn
  let f : ℕ × ℕ → ℤ × ℕ := fun p => ((p.2 * s : ℤ) - b * p.1, (p.1 - X - 1) / s)
  let tgt : Finset (ℤ × ℕ) := ((Finset.Icc (-(n : ℤ)) n).erase 0) ×ˢ Finset.range (D / s + 1)
  have hmaps : ∀ p ∈ G, f p ∈ tgt := by
    intro p hp
    obtain ⟨h1, h2, h3, h4⟩ := hG p hp
    simp only [tgt, f, Finset.mem_product, Finset.mem_erase, Finset.mem_Icc, Finset.mem_range]
    set v : ℤ := (p.2 * s : ℤ) - b * p.1 with hv
    have hna : v.natAbs ≤ n := by
      apply Nat.le_floor
      have e : ((v.natAbs : ℕ) : ℝ) = ((|v| : ℤ) : ℝ) := by
        rw [Int.abs_eq_natAbs]; rfl
      rw [e]; exact h4
    have hab : |v| ≤ (n : ℤ) := by rw [Int.abs_eq_natAbs]; exact_mod_cast hna
    refine ⟨⟨sub_ne_zero.2 h3, (abs_le.1 hab).1, (abs_le.1 hab).2⟩, ?_⟩
    have : (p.1 - X - 1) / s ≤ D / s := Nat.div_le_div_right (by omega)
    omega
  have hinj : Set.InjOn f G := by
    rintro ⟨q, a⟩ hp ⟨q', a'⟩ hp' hpp
    obtain ⟨h1, h2, h3, h4⟩ := hG _ hp
    obtain ⟨h1', h2', h3', h4'⟩ := hG _ hp'
    simp only [f, Prod.mk.injEq] at hpp h1 h1' h2 h2'
    obtain ⟨hv, hd⟩ := hpp
    have hdvd : (s : ℤ) ∣ (b : ℤ) * ((q' - X - 1 : ℕ) - (q - X - 1 : ℕ) : ℤ) := by
      refine ⟨(a' : ℤ) - a, ?_⟩
      have c1 : ((q - X - 1 : ℕ) : ℤ) = (q : ℤ) - X - 1 := by omega
      have c2 : ((q' - X - 1 : ℕ) : ℤ) = (q' : ℤ) - X - 1 := by omega
      rw [c1, c2]
      linarith
    have hg : Int.gcd (s : ℤ) (b : ℤ) = 1 := by
      rw [Int.gcd_natCast_natCast]; exact Nat.Coprime.symm hb
    have hdvd2 := Int.dvd_of_dvd_mul_right_of_gcd_one hdvd hg
    have hmod : (q - X - 1) ≡ (q' - X - 1) [MOD s] := (Nat.modEq_iff_dvd).2 hdvd2
    have hu : q - X - 1 = q' - X - 1 := by
      have e1 := Nat.div_add_mod (q - X - 1) s
      have e2 := Nat.div_add_mod (q' - X - 1) s
      unfold Nat.ModEq at hmod
      rw [hd] at e1
      omega
    have hq : q = q' := by omega
    subst hq
    have : (a : ℤ) * s = a' * s := by linarith
    have := mul_right_cancel₀ (by exact_mod_cast hs.ne' : (s : ℤ) ≠ 0) this
    have : a = a' := by exact_mod_cast this
    rw [this]
  have hcard : G.card ≤ tgt.card := Finset.card_le_card_of_injOn f hmaps hinj
  have htgt : tgt.card = (2 * n) * (D / s + 1) := by
    simp only [tgt, Finset.card_product, Finset.card_range]
    rw [Finset.card_erase_of_mem (by simp), Int.card_Icc]
    congr 1
    omega
  rw [htgt] at hcard
  have hc : (G.card : ℝ) ≤ (2 * (n : ℝ)) * (((D / s : ℕ) : ℝ) + 1) := by exact_mod_cast hcard
  have hnV : (n : ℝ) ≤ V := Nat.floor_le hV
  have hDs : ((D / s : ℕ) : ℝ) ≤ (D : ℝ) / s := Nat.cast_div_le
  calc (G.card : ℝ) ≤ (2 * (n : ℝ)) * (((D / s : ℕ) : ℝ) + 1) := hc
    _ ≤ 2 * V * ((D : ℝ) / s + 1) := by
        apply mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)



def E (L j : ℕ) : Set (ℝ × ℝ) :=
  {p | ∃ q a : ℕ, 4 ^ j < q ∧ q ≤ 4 ^ (j + 1) ∧ a < q ∧ Nat.Coprime a q ∧
    (a : ℝ) / q < p.1 ∧ p.1 ≤ (a : ℝ) / q + 1 / ((q : ℝ) ^ 2 * (8 * ((j : ℝ) + 1) * L)) ∧
    0 ≤ p.2 ∧ p.2 < 1 ∧ ∃ k : ℤ, 1 / 4 ≤ (q : ℝ) * p.2 - k ∧ (q : ℝ) * p.2 - k ≤ 1 / 2}

def E_measurable (L j : ℕ) : MeasurableSet (E L j) := by
  have h : E L j = ⋃ q : ℕ, ⋃ a : ℕ, ⋃ k : ℤ,
      ({_p : ℝ × ℝ | 4 ^ j < q ∧ q ≤ 4 ^ (j + 1) ∧ a < q ∧ Nat.Coprime a q} ∩
       ({p : ℝ × ℝ | (a : ℝ) / q < p.1} ∩
       ({p : ℝ × ℝ | p.1 ≤ (a : ℝ) / q + 1 / ((q : ℝ) ^ 2 * (8 * ((j : ℝ) + 1) * L))} ∩
       ({p : ℝ × ℝ | 0 ≤ p.2} ∩ ({p : ℝ × ℝ | p.2 < 1} ∩
       ({p : ℝ × ℝ | 1 / 4 ≤ (q : ℝ) * p.2 - k} ∩ {p : ℝ × ℝ | (q : ℝ) * p.2 - k ≤ 1 / 2})))))) := by
    ext p
    simp only [E, Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_inter_iff]
    constructor
    · rintro ⟨q, a, h1, h2, h3, h4, h5, h6, h7, h8, k, h9, h10⟩
      exact ⟨q, a, k, ⟨h1, h2, h3, h4⟩, h5, h6, h7, h8, h9, h10⟩
    · rintro ⟨q, a, k, ⟨h1, h2, h3, h4⟩, h5, h6, h7, h8, h9, h10⟩
      exact ⟨q, a, h1, h2, h3, h4, h5, h6, h7, h8, k, h9, h10⟩
  rw [h]
  refine MeasurableSet.iUnion (fun q => MeasurableSet.iUnion (fun a => MeasurableSet.iUnion
    (fun k => (MeasurableSet.const _).inter ?_)))
  refine (measurableSet_lt (by fun_prop) (by fun_prop)).inter
    ((measurableSet_le (by fun_prop) (by fun_prop)).inter
    ((measurableSet_le (by fun_prop) (by fun_prop)).inter
    ((measurableSet_lt (by fun_prop) (by fun_prop)).inter
    ((measurableSet_le (by fun_prop) (by fun_prop)).inter
    (measurableSet_le (by fun_prop) (by fun_prop))))))

def r_le (j L q : ℕ) (hL : 1 ≤ L) (hq : 0 < q) :
    1 / ((q : ℝ) ^ 2 * (8 * ((j : ℝ) + 1) * L)) ≤ 1 / (8 * (q : ℝ) ^ 2) := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hL' : (1 : ℝ) ≤ L := by exact_mod_cast hL
  apply one_div_le_one_div_of_le (by positivity)
  have : (8 : ℝ) ≤ 8 * ((j : ℝ) + 1) * L := by
    have : (1 : ℝ) ≤ ((j : ℝ) + 1) * L := by nlinarith [(Nat.cast_nonneg j : (0:ℝ) ≤ j)]
    nlinarith
  nlinarith [sq_nonneg (q : ℝ)]

def E_sub_box (L j : ℕ) (hL : 1 ≤ L) : E L j ⊆ Set.Ico 0 1 ×ˢ Set.Ico 0 1 := by
  rintro p ⟨q, a, h1, h2, h3, h4, h5, h6, h7, h8, k, h9, h10⟩
  have hq : 0 < q := by omega
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hr := r_le j L q hL hq
  have ha : (a : ℝ) + 1 ≤ q := by exact_mod_cast h3
  refine ⟨⟨le_trans (by positivity) h5.le, ?_⟩, ⟨h7, h8⟩⟩
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have e1 : 1 / (8 * (q : ℝ) ^ 2) < 1 / q := by
    apply one_div_lt_one_div_of_lt hq'; nlinarith
  have e2 : (a : ℝ) / q + 1 / q ≤ 1 := by
    rw [← add_div, div_le_one hq']; exact ha
  linarith

/-- two arcs of distinct reduced fractions in the same block are disjoint -/
def arc_disj (L j : ℕ) (hL : 1 ≤ L) (q a q' a' : ℕ) (hq1 : 4 ^ j < q) (hq2 : q ≤ 4 ^ (j + 1))
    (hq1' : 4 ^ j < q') (hq2' : q' ≤ 4 ^ (j + 1)) (hc : Nat.Coprime a q) (hc' : Nat.Coprime a' q')
    (hne : (q, a) ≠ (q', a')) (θ : ℝ)
    (h1 : (a : ℝ) / q < θ) (h2 : θ ≤ (a : ℝ) / q + 1 / ((q : ℝ) ^ 2 * (8 * ((j : ℝ) + 1) * L)))
    (h1' : (a' : ℝ) / q' < θ)
    (h2' : θ ≤ (a' : ℝ) / q' + 1 / ((q' : ℝ) ^ 2 * (8 * ((j : ℝ) + 1) * L))) : False := by
  have hq : 0 < q := by omega
  have hq' : 0 < q' := by omega
  have hsep := frac_sep a q a' q' hq hq' (red_ne' a q a' q' hc hc' hne hq)
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have hqr' : (0 : ℝ) < q' := by exact_mod_cast hq'
  have b1 : (q' : ℝ) < 4 * q := by
    have : q' < 4 * q := by rw [pow_succ] at hq2'; omega
    exact_mod_cast this
  have b2 : (q : ℝ) < 4 * q' := by
    have : q < 4 * q' := by rw [pow_succ] at hq2; omega
    exact_mod_cast this
  have r1 : 1 / (8 * (q : ℝ) ^ 2) ≤ 1 / ((q : ℝ) * q') := by
    apply one_div_le_one_div_of_le (by positivity); nlinarith
  have r2 : 1 / (8 * (q' : ℝ) ^ 2) ≤ 1 / ((q : ℝ) * q') := by
    apply one_div_le_one_div_of_le (by positivity); nlinarith
  have s1 := r_le j L q hL hq
  have s2 := r_le j L q' hL hq'
  rcases le_or_gt ((a : ℝ) / q) ((a' : ℝ) / q') with h | h
  · rw [abs_sub_comm, abs_of_nonneg (by linarith)] at hsep
    linarith
  · rw [abs_of_pos (by linarith)] at hsep
    linarith

def real_lower (L j : ℕ) (hL : 1 ≤ L) :
    1 / (16 * (8 * ((j : ℝ) + 1) * L)) ≤
      ∑ q ∈ Ioc (4 ^ j) (4 ^ (j + 1)), ∑ a ∈ (range q).filter (fun a => Nat.Coprime a q),
        ∑ k ∈ range q, (1 / ((q : ℝ) ^ 2 * (8 * ((j : ℝ) + 1) * L))) * (1 / (4 * (q : ℝ))) := by
  set T : ℝ := 8 * ((j : ℝ) + 1) * L with hT
  have hT0 : 0 < T := by
    have : (1 : ℝ) ≤ L := by exact_mod_cast hL
    positivity
  have inner : ∀ q ∈ Ioc (4 ^ j) (4 ^ (j + 1)),
      ∑ a ∈ (range q).filter (fun a => Nat.Coprime a q),
        ∑ k ∈ range q, (1 / ((q : ℝ) ^ 2 * T)) * (1 / (4 * (q : ℝ)))
      ≥ ((Nat.totient q : ℝ) / q) * (1 / (4 * (4 * (4 : ℝ) ^ j) * T)) := by
    intro q hq
    have hq0 : 0 < q := lt_of_le_of_lt (Nat.zero_le _) (Finset.mem_Ioc.1 hq).1
    have hqr : (0 : ℝ) < q := by exact_mod_cast hq0
    have hqQ : (q : ℝ) ≤ 4 * (4 : ℝ) ^ j := by
      have := (Finset.mem_Ioc.1 hq).2
      have : (q : ℝ) ≤ ((4 ^ (j + 1) : ℕ) : ℝ) := by exact_mod_cast this
      rw [Nat.cast_pow, pow_succ] at this; push_cast at this; linarith
    have hcard : ((range q).filter (fun a => Nat.Coprime a q)).card = Nat.totient q := by
      rw [Nat.totient_eq_card_coprime]
      congr 1
      exact Finset.filter_congr (fun a _ => Nat.coprime_comm)
    rw [Finset.sum_const, Finset.sum_const, Finset.card_range, hcard, nsmul_eq_mul, nsmul_eq_mul]
    have e : (q : ℝ) * (1 / ((q : ℝ) ^ 2 * T) * (1 / (4 * (q : ℝ)))) = 1 / (4 * q ^ 2 * T) := by
      field_simp
    rw [e, ge_iff_le]
    have ht : (0 : ℝ) ≤ Nat.totient q := Nat.cast_nonneg _
    have hk := mul_le_mul_of_nonneg_left hqQ (by positivity : (0:ℝ) ≤ 4 * q * T)
    calc (Nat.totient q : ℝ) / q * (1 / (4 * (4 * (4 : ℝ) ^ j) * T))
        = (Nat.totient q : ℝ) / (q * (4 * (4 * (4 : ℝ) ^ j) * T)) := by
          rw [div_mul_div_comm, mul_one]
      _ ≤ (Nat.totient q : ℝ) / (4 * q ^ 2 * T) :=
          div_le_div_of_nonneg_left ht (by positivity) (by nlinarith)
      _ = (Nat.totient q : ℝ) * (1 / (4 * q ^ 2 * T)) := by rw [mul_one_div]
  have hsum := Finset.sum_le_sum (fun q hq => (inner q hq).le)
  rw [← Finset.sum_mul] at hsum
  have hb := tot_block (4 ^ j) (by positivity)
  have e4 : 4 * 4 ^ j = 4 ^ (j + 1) := by ring
  rw [e4] at hb
  push_cast at hb
  have hpos : (0 : ℝ) < (4 : ℝ) ^ j := by positivity
  calc 1 / (16 * T) = ((4 : ℝ) ^ j) * (1 / (4 * (4 * (4 : ℝ) ^ j) * T)) := by
        field_simp; ring
    _ ≤ (∑ q ∈ Ioc (4 ^ j) (4 ^ (j + 1)), (Nat.totient q : ℝ) / q) *
          (1 / (4 * (4 * (4 : ℝ) ^ j) * T)) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity); linarith
    _ ≤ _ := hsum

def E_lower (L j : ℕ) (hL : 1 ≤ L) :
    ENNReal.ofReal (1 / (16 * (8 * ((j : ℝ) + 1) * L))) ≤ volume (E L j) := by
  set T : ℝ := 8 * ((j : ℝ) + 1) * L with hT
  have hT0 : 0 < T := by
    have : (1 : ℝ) ≤ L := by exact_mod_cast hL
    positivity
  have hnn : ∀ q : ℕ, 0 ≤ (1 / ((q : ℝ) ^ 2 * T)) * (1 / (4 * (q : ℝ))) := fun q =>
    mul_nonneg (div_nonneg zero_le_one (mul_nonneg (sq_nonneg _) hT0.le))
      (div_nonneg zero_le_one (by positivity))
  let Bx : ℕ → ℕ → ℕ → Set (ℝ × ℝ) := fun q a k =>
    Set.Ioc ((a : ℝ) / q) ((a : ℝ) / q + 1 / ((q : ℝ) ^ 2 * T)) ×ˢ
      Set.Icc (((k : ℝ) + 1 / 4) / q) (((k : ℝ) + 1 / 2) / q)
  have hBm : ∀ q a k, MeasurableSet (Bx q a k) := fun q a k =>
    measurableSet_Ioc.prod measurableSet_Icc
  have hvol : ∀ q a k, 0 < q → volume (Bx q a k) =
      ENNReal.ofReal ((1 / ((q : ℝ) ^ 2 * T)) * (1 / (4 * (q : ℝ)))) := by
    intro q a k hq
    have hqr : (0 : ℝ) < q := by exact_mod_cast hq
    simp only [Bx]
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc, Real.volume_Icc]
    have e1 : (a : ℝ) / q + 1 / ((q : ℝ) ^ 2 * T) - a / q = 1 / ((q : ℝ) ^ 2 * T) := by ring
    have e2 : ((k : ℝ) + 1 / 2) / q - ((k : ℝ) + 1 / 4) / q = 1 / (4 * (q : ℝ)) := by
      field_simp; ring
    rw [e1, e2, ← ENNReal.ofReal_mul (div_nonneg zero_le_one (mul_nonneg (sq_nonneg _) hT0.le))]
  -- disjointness
  have hdk : ∀ q, 0 < q → ∀ a, (↑(range q) : Set ℕ).PairwiseDisjoint (fun k => Bx q a k) := by
    intro q hq a k _ k' _ hkk
    rw [Function.onFun, Set.disjoint_left]
    rintro ⟨x, y⟩ ⟨_, hy1, hy2⟩ ⟨_, hy1', hy2'⟩
    have hqr : (0 : ℝ) < q := by exact_mod_cast hq
    rw [div_le_iff₀ hqr] at hy1 hy1'
    rw [le_div_iff₀ hqr] at hy2 hy2'
    rcases lt_or_gt_of_ne hkk with h | h
    · have : (k : ℝ) + 1 ≤ k' := by exact_mod_cast h
      linarith
    · have : (k' : ℝ) + 1 ≤ k := by exact_mod_cast h
      linarith
  have hda : ∀ q ∈ Ioc (4 ^ j) (4 ^ (j + 1)),
      (↑((range q).filter (fun a => Nat.Coprime a q)) : Set ℕ).PairwiseDisjoint
        (fun a => ⋃ k ∈ range q, Bx q a k) := by
    intro q hq a ha a' ha' haa
    rw [Function.onFun, Set.disjoint_left]
    intro p hp hp'
    simp only [Set.mem_iUnion] at hp hp'
    obtain ⟨k, _, hp1, _⟩ := hp
    obtain ⟨k', _, hp1', _⟩ := hp'
    simp only [Finset.coe_filter, Set.mem_setOf_eq] at ha ha'
    obtain ⟨hq1, hq2⟩ := Finset.mem_Ioc.1 hq
    exact arc_disj L j hL q a q a' hq1 hq2 hq1 hq2 ha.2 ha'.2
      (by intro h; exact haa (Prod.mk.inj h).2) p.1 hp1.1 hp1.2 hp1'.1 hp1'.2
  have hdq : (↑(Ioc (4 ^ j) (4 ^ (j + 1))) : Set ℕ).PairwiseDisjoint
      (fun q => ⋃ a ∈ (range q).filter (fun a => Nat.Coprime a q), ⋃ k ∈ range q, Bx q a k) := by
    intro q hq q' hq' hqq
    rw [Function.onFun, Set.disjoint_left]
    intro p hp hp'
    simp only [Set.mem_iUnion, Finset.mem_filter] at hp hp'
    obtain ⟨a, ha, k, _, hp1, _⟩ := hp
    obtain ⟨a', ha', k', _, hp1', _⟩ := hp'
    obtain ⟨hq1, hq2⟩ := Finset.mem_Ioc.1 hq
    obtain ⟨hq1', hq2'⟩ := Finset.mem_Ioc.1 hq'
    exact arc_disj L j hL q a q' a' hq1 hq2 hq1' hq2' ha.2 ha'.2
      (by intro h; exact hqq (Prod.mk.inj h).1) p.1 hp1.1 hp1.2 hp1'.1 hp1'.2
  have hsub : (⋃ q ∈ Ioc (4 ^ j) (4 ^ (j + 1)),
      ⋃ a ∈ (range q).filter (fun a => Nat.Coprime a q), ⋃ k ∈ range q, Bx q a k) ⊆ E L j := by
    intro p hp
    simp only [Set.mem_iUnion, Finset.mem_filter, Finset.mem_Ioc, Finset.mem_range] at hp
    obtain ⟨q, ⟨hq1, hq2⟩, a, ⟨ha, hc⟩, k, hk, ⟨hp1, hp2⟩, hp3, hp4⟩ := hp
    have hq0 : 0 < q := by omega
    have hqr : (0 : ℝ) < q := by exact_mod_cast hq0
    have hkq : (k : ℝ) + 1 ≤ q := by exact_mod_cast hk
    refine ⟨q, a, hq1, hq2, ha, hc, hp1, hp2, ?_, ?_, (k : ℤ), ?_, ?_⟩
    · exact le_trans (by positivity) hp3
    · calc p.2 ≤ ((k : ℝ) + 1 / 2) / q := hp4
        _ < 1 := by rw [div_lt_one hqr]; linarith
    · rw [div_le_iff₀ hqr] at hp3; push_cast; linarith
    · rw [le_div_iff₀ hqr] at hp4; push_cast; linarith
  refine le_trans ?_ (measure_mono hsub)
  rw [measure_biUnion_finset hdq (fun q _ => MeasurableSet.biUnion (Finset.countable_toSet _)
    (fun a _ => MeasurableSet.biUnion (Finset.countable_toSet _) (fun k _ => hBm q a k)))]
  have step : ∀ q ∈ Ioc (4 ^ j) (4 ^ (j + 1)),
      volume (⋃ a ∈ (range q).filter (fun a => Nat.Coprime a q), ⋃ k ∈ range q, Bx q a k)
      = ENNReal.ofReal (∑ a ∈ (range q).filter (fun a => Nat.Coprime a q),
          ∑ k ∈ range q, (1 / ((q : ℝ) ^ 2 * T)) * (1 / (4 * (q : ℝ)))) := by
    intro q hq
    have hq0 : 0 < q := lt_of_le_of_lt (Nat.zero_le _) (Finset.mem_Ioc.1 hq).1
    rw [measure_biUnion_finset (hda q hq) (fun a _ => MeasurableSet.biUnion
      (Finset.countable_toSet _) (fun k _ => hBm q a k))]
    rw [ENNReal.ofReal_sum_of_nonneg (fun a _ => Finset.sum_nonneg (fun k _ => hnn q))]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [measure_biUnion_finset (hdk q hq0 a) (fun k _ => hBm q a k)]
    rw [ENNReal.ofReal_sum_of_nonneg (fun k _ => hnn q)]
    exact Finset.sum_congr rfl (fun k _ => hvol q a k hq0)
  rw [Finset.sum_congr rfl step, ← ENNReal.ofReal_sum_of_nonneg
    (fun q _ => Finset.sum_nonneg (fun a _ => Finset.sum_nonneg (fun k _ => hnn q)))]
  exact ENNReal.ofReal_le_ofReal (real_lower L j hL)

def pair_bound (L i j s b q a : ℕ) (hL : 1 ≤ L) (hij : i < j)
    (hs1 : 4 ^ i < s) (hs2 : s ≤ 4 ^ (i + 1)) (hq1 : 4 ^ j < q) (hq2 : q ≤ 4 ^ (j + 1)) (θ : ℝ)
    (h1 : (b : ℝ) / s < θ) (h2 : θ ≤ (b : ℝ) / s + 1 / ((s : ℝ) ^ 2 * (8 * ((i : ℝ) + 1) * L)))
    (h1' : (a : ℝ) / q < θ) (h2' : θ ≤ (a : ℝ) / q + 1 / ((q : ℝ) ^ 2 * (8 * ((j : ℝ) + 1) * L))) :
    ((|(a * s : ℤ) - b * q| : ℤ) : ℝ) ≤ (4 : ℝ) ^ (j + 1) / (s * (8 * ((i : ℝ) + 1) * L)) := by
  have hs0 : 0 < s := lt_of_le_of_lt (Nat.zero_le _) hs1
  have hq0 : 0 < q := lt_of_le_of_lt (Nat.zero_le _) hq1
  have hsr : (0 : ℝ) < s := by exact_mod_cast hs0
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq0
  have hL' : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hsq : s < q := by
    have : 4 ^ (i + 1) ≤ 4 ^ j := Nat.pow_le_pow_right (by norm_num) hij
    omega
  have hsqr : (s : ℝ) < q := by exact_mod_cast hsq
  have hij' : (i : ℝ) + 1 ≤ (j : ℝ) + 1 := by have : (i : ℝ) < j := by exact_mod_cast hij
                                              linarith
  have hTi : 0 < 8 * ((i : ℝ) + 1) * L := by positivity
  have hrr : 1 / ((q : ℝ) ^ 2 * (8 * ((j : ℝ) + 1) * L)) ≤
      1 / ((s : ℝ) ^ 2 * (8 * ((i : ℝ) + 1) * L)) := by
    apply one_div_le_one_div_of_le (by positivity)
    have : (s : ℝ) ^ 2 ≤ (q : ℝ) ^ 2 := by nlinarith
    have h8 : 8 * ((i : ℝ) + 1) * L ≤ 8 * ((j : ℝ) + 1) * L := by nlinarith
    exact mul_le_mul this h8 hTi.le (by positivity)
  have habs : |(a : ℝ) / q - b / s| ≤ 1 / ((s : ℝ) ^ 2 * (8 * ((i : ℝ) + 1) * L)) := by
    rw [abs_le]; constructor <;> linarith
  have e : ((|(a * s : ℤ) - b * q| : ℤ) : ℝ) = |(a : ℝ) / q - b / s| * (q * s) := by
    rw [Int.cast_abs, ← abs_of_pos (by positivity : (0:ℝ) < q * s), ← abs_mul]
    congr 1
    push_cast
    field_simp
  rw [e]
  have hq4 : (q : ℝ) ≤ (4 : ℝ) ^ (j + 1) := by exact_mod_cast hq2
  calc |(a : ℝ) / q - b / s| * (q * s)
      ≤ 1 / ((s : ℝ) ^ 2 * (8 * ((i : ℝ) + 1) * L)) * (q * s) :=
        mul_le_mul_of_nonneg_right habs (by positivity)
    _ = q / (s * (8 * ((i : ℝ) + 1) * L)) := by field_simp
    _ ≤ (4 : ℝ) ^ (j + 1) / (s * (8 * ((i : ℝ) + 1) * L)) :=
        div_le_div_of_nonneg_right hq4 (by positivity)

def E_overlap (L i j : ℕ) (hL : 1 ≤ L) (hij : i < j) :
    volume (E L i ∩ E L j) ≤
      ENNReal.ofReal (384 / ((8 * ((i : ℝ) + 1) * L) * (8 * ((j : ℝ) + 1) * L))) := by
  classical
  set Ti : ℝ := 8 * ((i : ℝ) + 1) * L with hTi
  set Tj : ℝ := 8 * ((j : ℝ) + 1) * L with hTj
  have hL' : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hTi0 : 0 < Ti := by rw [hTi]; positivity
  have hTj0 : 0 < Tj := by rw [hTj]; positivity
  let Si : Finset (ℕ × ℕ) := ((Ioc (4 ^ i) (4 ^ (i + 1))) ×ˢ range (4 ^ (i + 1))).filter
    (fun p => p.2 < p.1 ∧ Nat.Coprime p.2 p.1)
  let V : ℕ → ℝ := fun s => (4 : ℝ) ^ (j + 1) / (s * Ti)
  let G : ℕ → ℕ → Finset (ℕ × ℕ) := fun s b =>
    ((Ioc (4 ^ j) (4 ^ (j + 1))) ×ˢ range (4 ^ (j + 1))).filter
      (fun p => p.2 < p.1 ∧ Nat.Coprime p.2 p.1 ∧ (p.2 * s : ℤ) ≠ b * p.1 ∧
        ((|(p.2 * s : ℤ) - b * p.1| : ℤ) : ℝ) ≤ V s)
  let Bx : ℕ × ℕ → Set (ℝ × ℝ) := fun p =>
    Set.Ioc ((p.2 : ℝ) / p.1) ((p.2 : ℝ) / p.1 + 1 / ((p.1 : ℝ) ^ 2 * Tj)) ×ˢ Set.Ico (0 : ℝ) 1
  have hsub : E L i ∩ E L j ⊆ ⋃ sb ∈ Si, ⋃ qa ∈ G sb.1 sb.2, Bx qa := by
    rintro ⟨θ, φ⟩ ⟨⟨s, b, hs1, hs2, hbs, hcb, h1, h2, -, -, -⟩,
      ⟨q, a, hq1, hq2, haq, hca, h1', h2', h7', h8', -⟩⟩
    simp only [Set.mem_iUnion, exists_prop]
    have hpb := pair_bound L i j s b q a hL hij hs1 hs2 hq1 hq2 θ h1 h2 h1' h2'
    have hsq : s ≠ q := by
      have : 4 ^ (i + 1) ≤ 4 ^ j := Nat.pow_le_pow_right (by norm_num) hij
      omega
    refine ⟨(s, b), ?_, (q, a), ?_, ⟨h1', h2'⟩, ⟨h7', h8'⟩⟩
    · simp only [Si, Finset.mem_filter, Finset.mem_product, Finset.mem_Ioc, Finset.mem_range]
      exact ⟨⟨⟨hs1, hs2⟩, by omega⟩, hbs, hcb⟩
    · simp only [G, Finset.mem_filter, Finset.mem_product, Finset.mem_Ioc, Finset.mem_range]
      refine ⟨⟨⟨hq1, hq2⟩, by omega⟩, haq, hca, red_ne a q b s hca hcb (Ne.symm hsq), hpb⟩
  -- bound for each sb
  set R : ℝ := 1 / ((4 : ℝ) ^ j * (4 : ℝ) ^ j * Tj) with hR
  have hR0 : 0 ≤ R := by rw [hR]; positivity
  have hbox : ∀ qa ∈ ((Ioc (4 ^ j) (4 ^ (j + 1))) ×ˢ range (4 ^ (j + 1))),
      volume (Bx qa) ≤ ENNReal.ofReal R := by
    rintro ⟨q, a⟩ hqa
    simp only [Finset.mem_product, Finset.mem_Ioc] at hqa
    have hq : ((4 : ℝ) ^ j) < q := by exact_mod_cast hqa.1.1
    have h4 : (0 : ℝ) < (4 : ℝ) ^ j := by positivity
    simp only [Bx]
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc, Real.volume_Ico]
    have e1 : (a : ℝ) / q + 1 / ((q : ℝ) ^ 2 * Tj) - a / q = 1 / ((q : ℝ) ^ 2 * Tj) := by ring
    rw [e1, sub_zero, ENNReal.ofReal_one, mul_one]
    apply ENNReal.ofReal_le_ofReal
    rw [hR]
    apply one_div_le_one_div_of_le (by positivity)
    have : (4 : ℝ) ^ j * (4 : ℝ) ^ j ≤ (q : ℝ) ^ 2 := by nlinarith
    exact mul_le_mul_of_nonneg_right this hTj0.le
  set W : ℝ := 32 / ((4 : ℝ) ^ i * (4 : ℝ) ^ i * Ti * Tj) with hW
  have hG : ∀ sb ∈ Si, ((G sb.1 sb.2).card : ℝ) * R ≤ W := by
    rintro ⟨s, b⟩ hsb
    simp only [Si, Finset.mem_filter, Finset.mem_product, Finset.mem_Ioc, Finset.mem_range] at hsb
    obtain ⟨⟨⟨hs1, hs2⟩, -⟩, hbs, hcb⟩ := hsb
    have hs0 : 0 < s := lt_of_le_of_lt (Nat.zero_le _) hs1
    have hsr : (0 : ℝ) < s := by exact_mod_cast hs0
    have hV0 : 0 ≤ V s := by simp only [V]; positivity
    have h4j : 4 ^ (j + 1) = 4 ^ j + 3 * 4 ^ j := by ring
    have hc := count_pairs s b (4 ^ j) (3 * 4 ^ j) hs0 hcb (V s) hV0 (G s b) (by
      intro p hp
      simp only [G, Finset.mem_filter, Finset.mem_product, Finset.mem_Ioc, Finset.mem_range] at hp
      obtain ⟨⟨⟨hp1, hp2⟩, -⟩, -, -, hp3, hp4⟩ := hp
      exact ⟨hp1, by omega, hp3, hp4⟩)
    have hsQ : (s : ℝ) ≤ (4 : ℝ) ^ j := by
      have : 4 ^ (i + 1) ≤ 4 ^ j := Nat.pow_le_pow_right (by norm_num) hij
      exact_mod_cast le_trans hs2 this
    have hsP : (4 : ℝ) ^ i < s := by exact_mod_cast hs1
    have hP0 : (0 : ℝ) < (4 : ℝ) ^ i := by positivity
    have hQ0 : (0 : ℝ) < (4 : ℝ) ^ j := by positivity
    push_cast at hc
    have hc2 : ((G s b).card : ℝ) ≤ 32 * (4 : ℝ) ^ j * (4 : ℝ) ^ j / (s * s * Ti) := by
      refine le_trans hc ?_
      simp only [V]
      have : 3 * (4 : ℝ) ^ j / s + 1 ≤ 4 * (4 : ℝ) ^ j / s := by
        rw [div_add_one hsr.ne', div_le_div_iff_of_pos_right hsr]; linarith
      calc 2 * ((4 : ℝ) ^ (j + 1) / (s * Ti)) * (3 * (4 : ℝ) ^ j / s + 1)
          ≤ 2 * ((4 : ℝ) ^ (j + 1) / (s * Ti)) * (4 * (4 : ℝ) ^ j / s) :=
            mul_le_mul_of_nonneg_left this (by positivity)
        _ = 32 * (4 : ℝ) ^ j * (4 : ℝ) ^ j / (s * s * Ti) := by
            rw [pow_succ]; field_simp; ring
    calc ((G s b).card : ℝ) * R ≤ 32 * (4 : ℝ) ^ j * (4 : ℝ) ^ j / (s * s * Ti) * R :=
          mul_le_mul_of_nonneg_right hc2 hR0
      _ = 32 / (s * s * Ti * Tj) := by rw [hR]; field_simp
      _ ≤ W := by
          rw [hW]
          apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
          have : (4 : ℝ) ^ i * (4 : ℝ) ^ i ≤ s * s := by nlinarith
          have := mul_le_mul_of_nonneg_right this (mul_pos hTi0 hTj0).le
          nlinarith
  have hcardS : (Si.card : ℝ) ≤ 12 * ((4 : ℝ) ^ i * (4 : ℝ) ^ i) := by
    have h1 : Si.card ≤ (Ioc (4 ^ i) (4 ^ (i + 1))).card * (range (4 ^ (i + 1))).card := by
      rw [← Finset.card_product]; exact Finset.card_filter_le _ _
    rw [Nat.card_Ioc, Finset.card_range] at h1
    have h2 : (4 ^ (i + 1) - 4 ^ i) * 4 ^ (i + 1) = 12 * (4 ^ i * 4 ^ i) := by
      rw [pow_succ]
      have : 4 ^ i * 4 - 4 ^ i = 3 * 4 ^ i := by omega
      rw [this]; ring
    rw [h2] at h1
    exact_mod_cast h1
  calc volume (E L i ∩ E L j) ≤ volume (⋃ sb ∈ Si, ⋃ qa ∈ G sb.1 sb.2, Bx qa) := measure_mono hsub
    _ ≤ ∑ sb ∈ Si, volume (⋃ qa ∈ G sb.1 sb.2, Bx qa) := measure_biUnion_finset_le _ _
    _ ≤ ∑ sb ∈ Si, ∑ qa ∈ G sb.1 sb.2, volume (Bx qa) :=
        Finset.sum_le_sum (fun sb _ => measure_biUnion_finset_le _ _)
    _ ≤ ∑ sb ∈ Si, ∑ qa ∈ G sb.1 sb.2, ENNReal.ofReal R := by
        refine Finset.sum_le_sum (fun sb _ => Finset.sum_le_sum (fun qa hqa => hbox qa ?_))
        exact (Finset.mem_filter.1 hqa).1
    _ = ∑ sb ∈ Si, ENNReal.ofReal (((G sb.1 sb.2).card : ℝ) * R) := by
        refine Finset.sum_congr rfl (fun sb _ => ?_)
        rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
          ENNReal.ofReal_natCast]
    _ ≤ ∑ sb ∈ Si, ENNReal.ofReal W :=
        Finset.sum_le_sum (fun sb hsb => ENNReal.ofReal_le_ofReal (hG sb hsb))
    _ = ENNReal.ofReal ((Si.card : ℝ) * W) := by
        rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
          ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal (384 / (Ti * Tj)) := by
        apply ENNReal.ofReal_le_ofReal
        have hP0 : (0 : ℝ) < (4 : ℝ) ^ i * (4 : ℝ) ^ i := by positivity
        calc (Si.card : ℝ) * W ≤ 12 * ((4 : ℝ) ^ i * (4 : ℝ) ^ i) * W :=
              mul_le_mul_of_nonneg_right hcardS (by rw [hW]; positivity)
          _ = 384 / (Ti * Tj) := by rw [hW]; field_simp; ring


def metric : ∃ c : ℝ, 0 < c ∧ ∀ L : ℕ, 1 ≤ L →
    ENNReal.ofReal c ≤ volume {p : ℝ × ℝ | ∃ᶠ j in atTop, p ∈ E L j} := by
  refine ⟨1 / (2 * 98304), by norm_num, ?_⟩
  intro L hL
  have hL' : (1 : ℝ) ≤ L := by exact_mod_cast hL
  set box : Set (ℝ × ℝ) := Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1 with hbox
  have hboxfin : volume box ≠ ⊤ := by
    rw [hbox, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico]
    simp
  haveI : IsFiniteMeasure (volume.restrict box) := isFiniteMeasure_restrict.2 hboxfin
  set ν := volume.restrict box with hν
  have hνE : ∀ A ⊆ box, ν A = volume A := fun A hA => Measure.restrict_eq_self _ hA
  have hsub : ∀ j, E L j ⊆ box := fun j => E_sub_box L j hL
  have hT : ∀ j : ℕ, 0 < 8 * ((j : ℝ) + 1) * L := fun j => by positivity
  have hlow : ∀ j : ℕ, 1 / (16 * (8 * ((j : ℝ) + 1) * L)) ≤ ν.real (E L j) := by
    intro j
    rw [measureReal_def, hνE _ (hsub j)]
    exact (ENNReal.ofReal_le_iff_le_toReal (ne_top_of_le_ne_top hboxfin
      (measure_mono (hsub j)))).1 (E_lower L j hL)
  have hov1 : ∀ i k : ℕ, i < k → ν.real (E L i ∩ E L k) ≤
      384 / ((8 * ((i : ℝ) + 1) * L) * (8 * ((k : ℝ) + 1) * L)) := by
    intro i k hik
    rw [measureReal_def, hνE _ (Set.inter_subset_left.trans (hsub i))]
    exact ENNReal.toReal_le_of_le_ofReal (by have := hT i; have := hT k; positivity)
      (E_overlap L i k hL hik)
  refine le_trans ?_ (Measure.restrict_le_self (μ := volume) (s := box)
    {p : ℝ × ℝ | ∃ᶠ j in atTop, p ∈ E L j})
  apply ks ν (E L) (E_measurable L) 98304 (by norm_num)
  · intro i k hik
    have key : ∀ i k : ℕ, i < k → ν.real (E L i ∩ E L k) ≤
        98304 * (ν.real (E L i) * ν.real (E L k)) := by
      intro i k hik
      refine le_trans (hov1 i k hik) ?_
      have h1 := hlow i
      have h2 := hlow k
      have hi := hT i
      have hk := hT k
      have e : 384 / ((8 * ((i : ℝ) + 1) * L) * (8 * ((k : ℝ) + 1) * L)) =
          98304 * ((1 / (16 * (8 * ((i : ℝ) + 1) * L))) * (1 / (16 * (8 * ((k : ℝ) + 1) * L)))) := by
        field_simp; ring
      rw [e]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact mul_le_mul h1 h2 (by positivity) (le_trans (by positivity) h1)
    rcases lt_or_gt_of_ne hik with h | h
    · exact key i k h
    · rw [Set.inter_comm, mul_comm (ν.real (E L i))]; exact key k i h
  · intro J
    have ht := Real.tendsto_sum_range_one_div_nat_succ_atTop
    have hev := (ht.eventually_ge_atTop
      ((∑ i ∈ Finset.range J, (1 / ((i : ℝ) + 1))) + 128 * L / 98304)).and
      (Filter.eventually_ge_atTop J)
    obtain ⟨K, hK2, hK1⟩ := hev.exists
    refine ⟨K, ?_⟩
    have hs : ∑ j ∈ Finset.Ico J K, (1 / ((j : ℝ) + 1)) ≥ 128 * L / 98304 := by
      rw [Finset.sum_Ico_eq_sub _ hK1]; linarith
    calc 1 / (98304 : ℝ) = (1 / (128 * L)) * (128 * L / 98304) := by field_simp
      _ ≤ (1 / (128 * L)) * ∑ j ∈ Finset.Ico J K, (1 / ((j : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left hs (by positivity)
      _ = ∑ j ∈ Finset.Ico J K, 1 / (16 * (8 * ((j : ℝ) + 1) * L)) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun j _ => ?_)
          field_simp; ring
      _ ≤ ∑ j ∈ Finset.Ico J K, ν.real (E L j) := Finset.sum_le_sum (fun j _ => hlow j)


end MetricPart

/-- real arithmetic core -/
def arith (A Lr Fv lq ln : ℝ) (hL : 30 ≤ Lr) (hA : 23 + Lr ^ 2 ≤ A)
    (hF : A * Lr * Real.log 2 - 8 - 8 * lq ≤ Fv) (hlq : lq ≤ A * (2 * Real.log 2))
    (hln : ln ≤ Real.log 2 + (A - 1) + (Lr - 1) + lq) (hlnpos : 0 < ln) :
    Lr / 10 ≤ Fv / ln := by
  rw [le_div_iff₀ hlnpos]
  have h2 := Real.log_two_gt_d9
  have h3 := Real.log_two_lt_d9
  have hA0 : 0 ≤ A := by nlinarith
  have hL0 : 0 ≤ Lr := by linarith
  have : Lr / 10 * ln ≤ Lr / 10 * (A * (1 + 2 * Real.log 2) + Lr) := by
    apply mul_le_mul_of_nonneg_left _ (by linarith)
    nlinarith
  have hh : 0.4 ≤ Lr * (0.8 * Real.log 2 - 0.1) - 16 * Real.log 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hL) (sub_nonneg.mpr h2.le)]
  have hAh : A * 0.4 ≤ A * (Lr * (0.8 * Real.log 2 - 0.1) - 16 * Real.log 2) :=
    mul_le_mul_of_nonneg_left hh hA0
  have e1 : Lr / 10 * (A * (1 + 2 * Real.log 2) + Lr) =
      A * Lr * Real.log 2 - 16 * A * Real.log 2
        - A * (Lr * (0.8 * Real.log 2 - 0.1) - 16 * Real.log 2) + Lr ^ 2 / 10 := by ring
  have e2 : 8 * (A * (2 * Real.log 2)) = 16 * A * Real.log 2 := by ring
  rw [e1] at this
  nlinarith

def key (L j : ℕ) (hL : 30 ≤ L) (hj : 23 + (L : ℝ) ^ 2 ≤ (j : ℝ) + 1) (p : ℝ × ℝ)
    (hp : p ∈ E L j) :
    ∃ n : ℕ, 4 ^ j ≤ n ∧ (L : ℝ) / 10 ≤ F p.1 p.2 (n + 1) / Real.log n := by
  obtain ⟨q, a, hq1, hq2, haq, hcop, h1, h2, -, -, hφ⟩ := hp
  have hq2' : 2 ≤ q := by
    have : 1 ≤ 4 ^ j := Nat.one_le_pow _ _ (by norm_num)
    omega
  set m := 2 * (j + 1) * L with hm
  have hm2 : 2 ≤ m := by
    have : 1 ≤ (j + 1) * L := Nat.one_le_iff_ne_zero.mpr (by positivity)
    rw [hm, mul_assoc]; omega
  have hmq : 4 ≤ m * q := by nlinarith
  refine ⟨m * q - 1, ?_, ?_⟩
  · have : q ≤ m * q := Nat.le_mul_of_pos_left q (by omega)
    omega
  have hn1 : m * q - 1 + 1 = m * q := by omega
  rw [hn1]
  set η := p.1 - a / q with hη
  have hqpos : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hT : (0 : ℝ) < 8 * ((j : ℝ) + 1) * L := by
    have : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
    positivity
  have hβ : (q : ℝ) ^ 2 * η ≤ 1 / (8 * ((j : ℝ) + 1) * L) := by
    have : η ≤ 1 / ((q : ℝ) ^ 2 * (8 * ((j : ℝ) + 1) * L)) := by rw [hη]; linarith
    calc (q : ℝ) ^ 2 * η ≤ (q : ℝ) ^ 2 * (1 / ((q : ℝ) ^ 2 * (8 * ((j : ℝ) + 1) * L))) :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ = 1 / (8 * ((j : ℝ) + 1) * L) := by field_simp
  have hη0 : 0 ≤ η := by rw [hη]; linarith
  have hmR : (m : ℝ) = 2 * ((j : ℝ) + 1) * L := by rw [hm]; push_cast; ring
  have hmβ : (m : ℝ) * ((q : ℝ) ^ 2 * η) ≤ 1 / 4 := by
    calc (m : ℝ) * ((q : ℝ) ^ 2 * η) ≤ m * (1 / (8 * ((j : ℝ) + 1) * L)) :=
          mul_le_mul_of_nonneg_left hβ (by positivity)
      _ = 1 / 4 := by rw [hmR]; field_simp; ring
  have hβ8 : (q : ℝ) ^ 2 * η ≤ 1 / 8 := by
    have hm1 : (2 : ℝ) ≤ m := by exact_mod_cast hm2
    nlinarith [mul_nonneg (sub_nonneg.mpr hm1) (mul_nonneg (show (0:ℝ) ≤ q ^ 2 by positivity) hη0)]
  have hB := block q a m hq2' hcop p.1 p.2 η (by rw [hη]; ring) hη0 hmβ hβ8 hφ
  have hlogq : Real.log q ≤ ((j : ℝ) + 1) * (2 * Real.log 2) := by
    have : (q : ℝ) ≤ 4 ^ (j + 1) := by exact_mod_cast hq2
    calc Real.log q ≤ Real.log ((4 : ℝ) ^ (j + 1)) := Real.log_le_log hqpos this
      _ = ((j : ℝ) + 1) * (2 * Real.log 2) := by
        rw [Real.log_pow, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
  have hlogq0 : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast (show 1 ≤ q by omega))
  apply arith ((j : ℝ) + 1) L _ (Real.log q) _ (by exact_mod_cast hL) hj
  · have : 32 * ((m : ℝ) * ((q : ℝ) ^ 2 * η)) * (1 + Real.log q) ≤ 8 * (1 + Real.log q) := by
      nlinarith
    have e : (m : ℝ) * (Real.log 2 / 2) = ((j : ℝ) + 1) * L * Real.log 2 := by rw [hmR]; ring
    linarith
  · exact hlogq
  · have hn : (((m * q - 1 : ℕ)) : ℝ) ≤ (m : ℝ) * q := by
      have : m * q - 1 ≤ m * q := Nat.sub_le _ _
      exact_mod_cast this
    have hnpos : (0 : ℝ) < ((m * q - 1 : ℕ) : ℝ) := by
      have : 0 < m * q - 1 := by omega
      exact_mod_cast this
    have hm0 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
    calc Real.log ((m * q - 1 : ℕ) : ℝ) ≤ Real.log ((m : ℝ) * q) := Real.log_le_log hnpos hn
      _ = Real.log 2 + Real.log ((j : ℝ) + 1) + Real.log L + Real.log q := by
        rw [Real.log_mul hm0.ne' hqpos.ne', hmR, Real.log_mul, Real.log_mul] <;> positivity
      _ ≤ Real.log 2 + (((j : ℝ) + 1) - 1) + ((L : ℝ) - 1) + Real.log q := by
        have := Real.log_le_sub_one_of_pos (show (0:ℝ) < (j : ℝ) + 1 by positivity)
        have := Real.log_le_sub_one_of_pos (show (0:ℝ) < (L : ℝ) by exact_mod_cast (show 0 < L by omega))
        linarith
  · apply Real.log_pos
    have : 1 < m * q - 1 := by omega
    exact_mod_cast this


def E_mono (i j : ℕ) : E (i + 2) j ⊆ E (i + 1) j := by
  rintro p ⟨q, a, h1, h2, h3, h4, h5, h6, h7⟩
  refine ⟨q, a, h1, h2, h3, h4, h5, le_trans h6 ?_, h7⟩
  have hq : (0 : ℝ) < q := by
    have : 0 < q := lt_of_le_of_lt (Nat.zero_le _) h1
    exact_mod_cast this
  apply add_le_add (le_refl _)
  apply one_div_le_one_div_of_le (by positivity)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  push_cast; linarith

def E_sub (L j : ℕ) : E L j ⊆ Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1 := by
  rintro p ⟨q, a, h1, h2, h3, h4, h5, h6, h7, h8, -⟩
  have hq : (0 : ℝ) < q := by
    have : 0 < q := lt_of_le_of_lt (Nat.zero_le _) h1
    exact_mod_cast this
  have hq1 : (2 : ℝ) ≤ q := by
    have : 1 ≤ 4 ^ j := Nat.one_le_pow _ _ (by norm_num)
    have : 2 ≤ q := by omega
    exact_mod_cast this
  refine ⟨⟨le_trans (by positivity) h5.le, ?_⟩, ⟨h7, h8⟩⟩
  have ha : (a : ℝ) + 1 ≤ q := by exact_mod_cast h3
  have hT : 1 ≤ 8 * ((j : ℝ) + 1) * L ∨ (L : ℝ) = 0 := by
    rcases Nat.eq_zero_or_pos L with h | h
    · right; exact_mod_cast h
    · left
      have : (1 : ℝ) ≤ L := by exact_mod_cast h
      nlinarith [show (0 : ℝ) ≤ j by positivity]
  rcases hT with hT | hT
  · have : 1 / ((q : ℝ) ^ 2 * (8 * ((j : ℝ) + 1) * L)) < 1 / q := by
      apply one_div_lt_one_div_of_lt hq
      nlinarith [mul_le_mul_of_nonneg_left hT (show (0:ℝ) ≤ (q:ℝ)^2 by positivity)]
    have : (a : ℝ) / q + 1 / q ≤ 1 := by
      rw [← add_div, div_le_one hq]; exact ha
    linarith
  · rw [hT] at h6; simp at h6; linarith

noncomputable def H (i : ℕ) : Set (ℝ × ℝ) := {p | ∃ᶠ j in atTop, p ∈ E (i + 1) j}

def H_eq (i : ℕ) : H i = Filter.limsup (fun j => E (i + 1) j) atTop := by
  ext p; simp only [H, Set.mem_ofPred_eq]; rw [Filter.mem_limsup_iff_frequently_mem]

def H_anti : Antitone H := by
  apply antitone_nat_of_succ_le
  intro i p hp
  exact hp.mono (fun j hj => E_mono i j hj)

def top_of_mem (p : ℝ × ℝ) (hp : ∀ i, p ∈ H i) :
    limsup (fun n : ℕ => ((F p.1 p.2 (n + 1) / Real.log n : ℝ) : EReal)) atTop = ⊤ := by
  rw [EReal.eq_top_iff_forall_lt]
  intro y
  obtain ⟨L, hL⟩ := exists_nat_gt (max 30 (10 * (y + 1)))
  have hL4 : 30 ≤ L := by
    have : (30 : ℝ) < L := lt_of_le_of_lt (le_max_left _ _) hL
    exact_mod_cast this.le
  have hyL : y < (L : ℝ) / 10 := by
    have := lt_of_le_of_lt (le_max_right _ _) hL; linarith
  have hfr : ∃ᶠ j in atTop, p ∈ E L j := by
    have := hp (L - 1); simp only [H, Set.mem_ofPred_eq] at this
    rwa [show L - 1 + 1 = L by omega] at this
  have hfr2 : ∃ᶠ n : ℕ in atTop, (((L : ℝ) / 10 : ℝ) : EReal) ≤
      ((F p.1 p.2 (n + 1) / Real.log n : ℝ) : EReal) := by
    rw [Filter.frequently_atTop] at hfr ⊢
    intro N
    obtain ⟨K, hK⟩ := exists_nat_gt (23 + (L : ℝ) ^ 2)
    obtain ⟨j, hj, hjE⟩ := hfr (max N K)
    have hj' : 23 + (L : ℝ) ^ 2 ≤ (j : ℝ) + 1 := by
      have : (K : ℝ) ≤ j := by exact_mod_cast le_trans (le_max_right _ _) hj
      linarith
    obtain ⟨n, hn, hratio⟩ := key L j hL4 hj' p hjE
    refine ⟨n, ?_, EReal.coe_le_coe_iff.mpr hratio⟩
    have : j < 4 ^ j := Nat.lt_pow_self (by norm_num)
    have := le_trans (le_max_left _ _) hj
    omega
  calc (y : EReal) < (((L : ℝ) / 10 : ℝ) : EReal) := EReal.coe_lt_coe_iff.mpr hyL
    _ ≤ _ := le_limsup_of_frequently_le' hfr2

def disproof : ¬ (∀ᵐ p : ℝ × ℝ ∂(volume.restrict (Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1)),
      ∃ c : ℝ, 0 < c ∧
        limsup (fun n : ℕ => (↑(F p.1 p.2 (n + 1) / Real.log n) : EReal)) atTop = (c : EReal)) := by
  intro h
  obtain ⟨c, hc, hmet⟩ := metric
  have hbox : MeasurableSet (Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1) :=
    measurableSet_Ico.prod measurableSet_Ico
  have hG : ENNReal.ofReal c ≤ volume (⋂ i, H i) := by
    rw [H_anti.measure_iInter]
    · exact le_iInf (fun i => hmet (i + 1) (by omega))
    · intro i; rw [H_eq]; exact (MeasurableSet.measurableSet_limsup (fun j => E_measurable _ j)).nullMeasurableSet
    · refine ⟨0, ne_top_of_le_ne_top (b := volume (Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1)) ?_ ?_⟩
      · rw [Measure.volume_eq_prod, Measure.prod_prod]; simp
      · apply measure_mono
        intro p hp
        obtain ⟨j, hj⟩ := (show ∃ᶠ j in atTop, p ∈ E 1 j from hp).exists
        exact E_sub 1 j hj
  rw [ae_iff, Measure.restrict_apply' hbox] at h
  have hsub : (⋂ i, H i) ⊆ {p : ℝ × ℝ | ¬ ∃ c : ℝ, 0 < c ∧
        limsup (fun n : ℕ => (↑(F p.1 p.2 (n + 1) / Real.log n) : EReal)) atTop = (c : EReal)}
        ∩ (Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1) := by
    intro p hp
    rw [Set.mem_iInter] at hp
    refine ⟨?_, ?_⟩
    · rintro ⟨c', -, hc'⟩
      rw [top_of_mem p hp] at hc'
      exact EReal.coe_ne_top c' hc'.symm
    · obtain ⟨j, hj⟩ := (hp 0).exists
      exact E_sub 1 j hj
  have := le_trans hG (measure_mono hsub)
  rw [h] at this
  simp at this
  linarith

end OMA.Aux180218

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_180218.main) := by
  intro h
  exact OMA.Aux180218.disproof h
