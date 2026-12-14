import OMAStatements.S_oeis_a351336

/-
For M = 2^a * 3^31, choose factors of 3^M - 1 whose product is one modulo M.
A pair of rows supplies fifteen independent choices with equal leading terms.
Changing the first r choices corrects four binary digits at almost no log cost.
This frees other factors to approximate a prescribed logarithm by binary
expansion and translations by multiples of log 2. The error tends to zero as
the starting row tends to infinity. The construction is in grid_points and
the uniform covering argument ends at log_dense.
-/

namespace A351336

open Finset Real Filter

/- Factorization and congruences. Each row is X i ^ B + 1. -/

def B : ℕ := 3 * 9 ^ 15

def K (i : ℕ) : ℕ := 2 * i + 6

def J (i : ℕ) : ℕ := 2 * i + 4

def X (i : ℕ) : ℕ := 3 ^ (2 ^ i)

def T (x : ℕ) : ℕ := x * (x - 1) + 1

def G (i : ℕ) : ℕ := T (X i)

def F (i : ℕ) : ℕ := (X i + 1) / 2

lemma Bpos : 0 < B := by decide

lemma Bsmall : B ≤ 2 ^ 64 := by decide

lemma KJ (i : ℕ) : K i = J i + 2 := by unfold K J; omega

lemma Xsq (i : ℕ) : X (i+1) = X i ^ 2 := by
  unfold X
  rw [pow_succ, pow_mul]

lemma Xlarge (i : ℕ) : 3 ≤ X i := by
  exact Nat.le_self_pow (by positivity : (2:ℕ) ^ i ≠ 0) 3

lemma Xlower (i : ℕ) : 2 ^ i ≤ X i := by
  exact Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by decide : 2 ≤ 3) _)

lemma twoF (i : ℕ) : 2 * F i = X i + 1 := by
  apply Nat.mul_div_cancel'
  rw [← even_iff_two_dvd]
  exact ((show Odd (3:ℕ) by decide).pow (n := 2 ^ i)).add_one

lemma Fgt (i : ℕ) : 1 < F i := by
  have := twoF i
  have := Xlarge i
  omega

lemma Tpos (x : ℕ) : 0 < T x := by unfold T; omega

lemma Tadd {x : ℕ} (hx : 1 ≤ x) : T x + x = x ^ 2 + 1 := by
  unfold T
  rw [add_right_comm, ← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hx, sq]

lemma Tfact {x : ℕ} (hx : 1 ≤ x) : (x+1) * T x = x ^ 3 + 1 := by
  have ht := Tadd hx
  nlinarith [congrArg (fun z => x * z) ht]

lemma Tmod {x m : ℕ} (hx : x ≡ 1 [MOD m]) : T x ≡ 1 [MOD m] := by
  apply Nat.add_modEq_right_iff.mpr
  exact dvd_mul_of_dvd_right hx.symm.dvd' _

lemma Tone {x m : ℕ} (hx : m ∣ x) : T x ≡ 1 [MOD m] :=
  Nat.add_modEq_right_iff.mpr (dvd_mul_of_dvd_left hx _)

lemma Xdvd {i : ℕ} (hi : 5 ≤ i) : B ∣ X i :=
  pow_dvd_pow 3 (show 31 ≤ 2 ^ i from
    le_trans (by decide : 31 ≤ 2 ^ 5) (Nat.pow_le_pow_right (by decide) hi))

lemma ones_mul {x y m : ℕ} (hx : x ≡ 1 [MOD m]) (hy : y ≡ 1 [MOD m]) :
    x * y ≡ 1 [MOD m] := by simpa only [one_mul] using hx.mul hy

lemma one_pow_mod {x m : ℕ} (hx : x ≡ 1 [MOD m]) (n : ℕ) :
    x ^ n ≡ 1 [MOD m] := by simpa only [one_pow] using hx.pow n

lemma mod_two_mono {x y i j : ℕ} (hij : i ≤ j) (h : x ≡ y [MOD 2 ^ j]) :
    x ≡ y [MOD 2 ^ i] := h.of_dvd (pow_dvd_pow _ hij)

/- The first three significant bits after subtracting one. -/

def Bits (i x r : ℕ) : Prop :=
  ∃ u : ℕ, x = 1 + 2 ^ (i+2) * u ∧ u ≡ r [MOD 8]

lemma Bits.one {i x r : ℕ} (h : Bits i x r) : x ≡ 1 [MOD 2 ^ (i+2)] := by
  obtain ⟨u, rfl, _⟩ := h
  simp

lemma Bits.sq {i x r : ℕ} (hi : 3 ≤ i) (h : Bits i x r) :
    Bits (i+1) (x^2) r := by
  obtain ⟨u, rfl, hu⟩ := h
  refine ⟨u + 2 ^ (i+1) * u^2, ?_, ?_⟩
  · ring
  · refine Nat.ModEq.trans (Nat.add_modEq_left_iff.mpr ?_) hu
    exact dvd_mul_of_dvd_left (pow_dvd_pow 2 (show 3 ≤ i+1 by omega)) _

lemma Bits.cube {i x r : ℕ} (hi : 3 ≤ i) (h : Bits i x r) :
    Bits i (x^3) (3*r) := by
  obtain ⟨u, rfl, hu⟩ := h
  refine ⟨3*u + 2 ^ (i+2) * (3*u^2 + 2 ^ (i+2)*u^3), ?_, ?_⟩
  · ring
  · refine Nat.ModEq.trans (Nat.add_modEq_left_iff.mpr ?_) (hu.mul_left 3)
    exact dvd_mul_of_dvd_left (pow_dvd_pow 2 (show 3 ≤ i+2 by omega)) _

lemma Xbits {i : ℕ} (hi : 3 ≤ i) : Bits i (X i) 5 := by
  induction i, hi using Nat.le_induction with
  | base => exact ⟨205, by decide, by decide⟩
  | succ i hi ih => rw [Xsq]; exact ih.sq hi

def Y (i j : ℕ) : ℕ := (X i ^ 3) ^ (9 ^ j)

lemma Ybits {i : ℕ} (hi : 3 ≤ i) (j : ℕ) : Bits i (Y i j) 7 := by
  induction j with
  | zero =>
    rw [Y, pow_zero, pow_one]
    obtain ⟨u, hu, hv⟩ := (Xbits hi).cube hi
    exact ⟨u, hu, hv.trans (by decide)⟩
  | succ j ih =>
    have hy : Y i (j+1) = (Y i j ^ 3)^3 := by
      unfold Y
      rw [pow_succ 9 j, pow_mul, ← pow_mul _ 3 3]
    rw [hy]
    obtain ⟨u, hu, hv⟩ := (ih.cube hi).cube hi
    exact ⟨u, hu, hv.trans (by decide)⟩

lemma Xone {i : ℕ} (hi : 3 ≤ i) : X i ≡ 1 [MOD 2 ^ (i+2)] :=
  (Xbits hi).one

lemma Fone {i : ℕ} (hi : 3 ≤ i) : F i ≡ 1 [MOD 2 ^ (i+1)] := by
  apply Nat.ModEq.mul_left_cancel' (by decide : (2:ℕ) ≠ 0)
  rw [twoF, ← pow_succ']
  exact (Xone hi).add_right 1

lemma Gbit {i : ℕ} (hi : 3 ≤ i) :
    G i ≡ 1 + 2 ^ (i+2) [MOD 2 ^ (i+2) * 2] := by
  obtain ⟨u, hu, hv⟩ := Xbits hi
  have hu1 : u ≡ 1 [MOD 2] :=
    (hv.of_dvd (by decide : 2 ∣ 8)).trans (by decide)
  have hx1 : X i ≡ 1 [MOD 2] :=
    mod_two_mono (show 1 ≤ i+2 by omega) (Xone hi)
  have hh := (ones_mul hx1 hu1).mul_left' (2 ^ (i+2))
  rw [mul_one] at hh
  unfold G T
  rw [show X i - 1 = 2 ^ (i+2) * u by omega, mul_left_comm, add_comm _ 1]
  exact hh.add_left 1

/- Each switch changes the product at a prescribed binary position. -/

def lo (y : ℕ) : ℕ := T y * T (y ^ 2)
def up (y : ℕ) : ℕ := T (y ^ 3)

/- T(y^3) and T(y) T(y^2) occupy disjoint slots within the two rows.
Both are asymptotic to y^6. Their difference has a controlled residue. -/

lemma switch_eq {y : ℕ} (hy : 1 ≤ y) :
    up y = lo y + y * (y^2 - 1)^2 := by
  have hy2 : 1 ≤ y^2 := one_le_pow₀ hy
  have hy3 : 1 ≤ y^3 := one_le_pow₀ hy
  unfold up lo T
  zify [hy, hy2, hy3]
  ring

lemma square_residue {w : ℕ} (hw : w ≡ 7 [MOD 8]) : w^2 ≡ 1 [MOD 16] := by
  have hw' : w % 8 = 7 := hw
  have h7 : 7 ≤ w := by omega
  obtain ⟨a, rfl⟩ := (Nat.modEq_iff_exists_eq_add h7).mp hw.symm
  rw [show (7+8*a)^2 = 1 + 16*(3+7*a+4*a^2) by ring]
  simp

lemma switch_mod {i : ℕ} (hi : 3 ≤ i) (j : ℕ) :
    up (Y i j) ≡ lo (Y i j) + 2 ^ K i [MOD 2 ^ K i * 16] := by
  have hb := Ybits hi j
  have h16 : Y i j ≡ 1 [MOD 16] :=
    mod_two_mono (show 4 ≤ i+2 by omega) hb.one
  obtain ⟨w, hw, hw'⟩ := hb.sq hi
  have h := (ones_mul h16 (square_residue hw')).mul_left' (2 ^ K i)
  rw [mul_one] at h
  rw [switch_eq (show 1 ≤ Y i j by change 0 < Y i j; unfold Y X; positivity),
      show Y i j ^ 2 - 1 = 2 ^ (i+1+2) * w by omega, mul_pow, ← pow_mul,
      show (i+1+2)*2 = K i by unfold K; omega, mul_left_comm (Y i j)]
  exact h.add_left _

lemma add_digit {d t a b : ℕ} (ht : 0 < t) (hab : a ≡ b [MOD d]) (hba : b ≤ a) :
    ∃ r < t, a + d*r ≡ b [MOD d*t] := by
  obtain ⟨q, hq⟩ := (Nat.modEq_iff_exists_eq_add hba).mp hab.symm
  refine ⟨(t - q % t) % t, Nat.mod_lt _ ht, ?_⟩
  have hh : q + (t - q % t) % t ≡ 0 [MOD t] := by
    refine (Nat.ModEq.add (Nat.mod_modEq q t).symm (Nat.mod_modEq _ _)).trans ?_
    rw [Nat.add_sub_of_le (Nat.mod_lt q ht).le]
    exact Nat.modulus_modEq_zero
  rw [hq, add_assoc, ← mul_add]
  simpa only [mul_zero, add_zero] using (hh.mul_left' d).add_left b

lemma pos_of_one {d a : ℕ} (hd : 1 < d) (ha : a ≡ 1 [MOD d]) : 1 ≤ a := by
  have h : a % d = 1 := by rw [show a % d = 1 % d from ha, Nat.mod_eq_of_lt hd]
  exact h ▸ Nat.mod_le a d

/- Logarithmic size estimates. -/

noncomputable def lg (n : ℕ) : ℝ := Real.log n
noncomputable def err (i : ℕ) : ℝ := 1 / (2:ℝ)^i

lemma lg_mul {m n : ℕ} (hm : 0 < m) (hn : 0 < n) : lg (m*n) = lg m + lg n := by
  unfold lg
  rw [Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]

lemma lg_pow (m n : ℕ) : lg (m^n) = (n:ℝ) * lg m := by
  unfold lg
  rw [Nat.cast_pow, Real.log_pow]

lemma lg_mono {m n : ℕ} (hm : 0 < m) (hmn : m ≤ n) : lg m ≤ lg n :=
  Real.log_le_log (by positivity) (by exact_mod_cast hmn)

lemma lg_nn {m : ℕ} (hm : 0 < m) : 0 ≤ lg m :=
  Real.log_nonneg (by exact_mod_cast hm)

lemma err_pos (i : ℕ) : 0 < err i := by unfold err; positivity

lemma err_step (i : ℕ) : 2 * err (i+1) = err i := by
  unfold err
  rw [pow_succ]
  field_simp

lemma err_mono {i j : ℕ} (h : i ≤ j) : err j ≤ err i :=
  one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) h)

lemma lg_ratio {m n : ℕ} {c : ℝ} (hm : 0 < m) (hn : 0 < n)
    (h : (n:ℝ) ≤ (1+c)*m) : lg n - lg m ≤ c := by
  unfold lg
  rw [← Real.log_div (by positivity) (by positivity)]
  have hdiv := (div_le_iff₀ (by positivity : 0 < (m:ℝ))).mpr h
  exact (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)

lemma lg_gap {m n i : ℕ} (c : ℕ) (hm : 0 < m) (hle : m ≤ n)
    (h : 2 ^ i * n ≤ 2 ^ i * m + c * m) :
    |lg n - lg m| ≤ (c:ℝ) * err i := by
  rw [abs_of_nonneg (sub_nonneg.mpr (lg_mono hm hle))]
  apply lg_ratio hm (lt_of_lt_of_le hm hle)
  have h' : (2:ℝ)^i * n ≤ 2^i * m + (c:ℝ)*m := by exact_mod_cast h
  unfold err
  field_simp
  nlinarith

lemma Tbig {x : ℕ} (hx : 1 ≤ x) : x^2 ≤ 2 * T x := by
  have h := Tadd hx
  suffices 2*x ≤ x^2 + 2 by omega
  cases x with
  | zero => decide
  | succ k => nlinarith

lemma switch_gap {y i : ℕ} (hy : 2 ^ i ≤ y) :
    |lg (up y) - lg (lo y)| ≤ 4 * err i := by
  have hy1 : 1 ≤ y := le_trans (Nat.two_pow_pos i) hy
  have h : 2 ^ i * (y * (y^2 - 1)^2) ≤ 4 * lo y :=
    calc
      _ ≤ y * (y * (y^2)^2) := by gcongr; exact Nat.sub_le _ _
      _ = y^2 * (y^2)^2 := by ring
      _ ≤ 2 * T y * (2 * T (y^2)) :=
        Nat.mul_le_mul (Tbig hy1) (Tbig (one_le_pow₀ hy1))
      _ = _ := by unfold lo; ring
  have hlo : 0 < lo y := Nat.mul_pos (Tpos _) (Tpos _)
  rw [switch_eq hy1]
  have h' := lg_gap (i := i) 4 hlo
    (Nat.le_add_right (lo y) (y * (y^2-1)^2)) (by rw [mul_add]; omega)
  norm_num at h'
  exact h'

lemma Ylarge (i j : ℕ) : 2 ^ i ≤ Y i j :=
  (Xlower i).trans ((Nat.le_self_pow (by decide : (3:ℕ) ≠ 0) _).trans
    (Nat.le_self_pow (by positivity : (9:ℕ)^j ≠ 0) _))

lemma Ypos (i j : ℕ) : 1 ≤ Y i j := le_trans (Nat.two_pow_pos i) (Ylarge i j)

lemma Ysq (i j : ℕ) : Y (i+1) j = (Y i j)^2 := by
  unfold Y
  rw [Xsq]
  simp only [← pow_mul]
  congr 1
  ring

def band (i n : ℕ) : ℕ :=
  ∏ j ∈ range n, T (Y i j) * up (Y i j)

def C (i : ℕ) : ℕ := band i 15

lemma band_fact (i n : ℕ) :
    (X i ^ 3 + 1) * band i n = Y i n + 1 := by
  induction n with
  | zero => simp [band, Y]
  | succ n ih =>
    have hy : Y i (n+1) = ((Y i n)^3)^3 := by
      unfold Y
      rw [pow_succ 9 n, pow_mul, ← pow_mul _ 3 3]
    rw [hy]
    unfold band at *
    rw [prod_range_succ, ← mul_assoc, ih, ← mul_assoc, Tfact (Ypos i n)]
    exact Tfact (one_le_pow₀ (Ypos i n))

lemma row_fact (i : ℕ) :
    (2 * F i) * G i * C i = X i ^ B + 1 := by
  rw [twoF, G, Tfact (le_trans (by decide) (Xlarge i)), C, band_fact, Y, B, pow_mul]

def sw (i n r : ℕ) : ℕ :=
  ∏ j ∈ range n, if j < r then up (Y i j) else lo (Y i j)

lemma sw_succ (i n r : ℕ) :
    sw i (n+1) r = sw i n r * (if n < r then up (Y i n) else lo (Y i n)) := by
  unfold sw
  rw [prod_range_succ]

lemma lo_pos (y : ℕ) : 0 < lo y := Nat.mul_pos (Tpos _) (Tpos _)

lemma up_pos (y : ℕ) : 0 < up y := Tpos _

lemma sw_pos (i n r : ℕ) : 0 < sw i n r := by
  apply Finset.prod_pos
  intro j _
  split
  · exact up_pos _
  · exact lo_pos _

lemma sw_dvd (i r : ℕ) : sw i 15 r ∣ C i * C (i+1) := by
  unfold C band sw
  rw [← prod_mul_distrib]
  apply Finset.prod_dvd_prod_of_dvd
  intro j _
  rw [Ysq]
  split
  · exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  · exact mul_dvd_mul (dvd_mul_right _ _) (dvd_mul_right _ _)

lemma sw_mod_general {i m : ℕ} (n r : ℕ)
    (h : ∀ j k : ℕ, 0 < k → T (Y i j ^ k) ≡ 1 [MOD m]) :
    sw i n r ≡ 1 [MOD m] := by
  induction n with
  | zero => simp [sw, Nat.ModEq]
  | succ n ih =>
    rw [sw_succ]
    apply ones_mul ih
    split
    · exact h n 3 (by decide)
    · exact ones_mul (by simpa only [pow_one] using h n 1 (by decide)) (h n 2 (by decide))

lemma sw_B {i : ℕ} (hi : 5 ≤ i) (n r : ℕ) : sw i n r ≡ 1 [MOD B] := by
  apply sw_mod_general
  intro j k hk
  apply Tone
  exact ((Xdvd hi).trans (dvd_pow_self _ (by decide : (3:ℕ) ≠ 0))).trans
    ((dvd_pow_self _ (by positivity : (9:ℕ)^j ≠ 0)).trans (dvd_pow_self _ hk.ne'))

lemma sw_one {i : ℕ} (hi : 3 ≤ i) (n r : ℕ) :
    sw i n r ≡ 1 [MOD 2 ^ (i+2)] := by
  apply sw_mod_general
  intro j k _
  exact Tmod (one_pow_mod (Ybits hi j).one k)

lemma sw_16 {i : ℕ} (hi : 3 ≤ i) (n r : ℕ) : sw i n r ≡ 1 [MOD 16] :=
  mod_two_mono (show 4 ≤ i+2 by omega) (sw_one hi n r)

lemma mod_step {a b x y d r s : ℕ} (ha : a ≡ 1 [MOD 16]) (hy : y ≡ 1 [MOD 16])
    (hab : a ≡ b + d*r [MOD d*16]) (hxy : x ≡ y + d*s [MOD d*16]) :
    a*x ≡ b*y + d*(r+s) [MOD d*16] := by
  calc
    _ ≡ a*(y + d*s) [MOD d*16] := hxy.mul_left a
    _ = a*y + d*(a*s) := by ring
    _ ≡ (b + d*r)*y + d*(1*s) [MOD d*16] :=
      (hab.mul_right y).add ((ha.mul_right s).mul_left' d)
    _ = b*y + d*(r*y) + d*s := by ring
    _ ≡ b*y + d*(r*1) + d*s [MOD d*16] :=
      (((hy.mul_left r).mul_left' d).add_left _).add_right _
    _ = _ := by ring

lemma sw_mod {i : ℕ} (hi : 3 ≤ i) (n r : ℕ) :
    sw i n r ≡ sw i n 0 + 2 ^ K i * min n r [MOD 2 ^ K i * 16] := by
  induction n with
  | zero => simp [sw, Nat.ModEq]
  | succ n ih =>
    have hy : Y i n ≡ 1 [MOD 16] :=
      mod_two_mono (show 4 ≤ i+2 by omega) (Ybits hi n).one
    have hlo : lo (Y i n) ≡ 1 [MOD 16] := ones_mul (Tmod hy) (Tmod (one_pow_mod hy 2))
    rw [sw_succ, sw_succ, if_neg (Nat.not_lt_zero n)]
    by_cases h : n < r
    · rw [if_pos h, show min (n+1) r = min n r + 1 by omega]
      exact mod_step (sw_16 hi n r) hlo ih (by rw [mul_one]; exact switch_mod hi n)
    · rw [if_neg h, show min (n+1) r = min n r + 0 by omega]
      exact mod_step (sw_16 hi n r) hlo ih (by simp [Nat.ModEq])

lemma sw_gap (i n r : ℕ) :
    |lg (sw i n r) - lg (sw i n 0)| ≤ (n:ℝ) * (4 * err i) := by
  induction n with
  | zero => simp [sw]
  | succ n ih =>
    rw [sw_succ, sw_succ, if_neg (Nat.not_lt_zero n), lg_mul (sw_pos ..) (lo_pos _)]
    push_cast
    split
    · rw [lg_mul (sw_pos ..) (up_pos _)]
      have h := switch_gap (Ylarge i n)
      rw [abs_le] at ih h ⊢
      constructor <;> linarith
    · rw [lg_mul (sw_pos ..) (lo_pos _), add_sub_add_right_eq_sub]
      linarith [err_pos i]

lemma lift_sw {i w : ℕ} (hi : 3 ≤ i)
    (hw : w * sw i 15 0 ≡ 1 [MOD 2 ^ K i]) :
    ∃ r : ℕ, w * sw i 15 r ≡ 1 [MOD 2 ^ K (i+2)] := by
  have h16 : w ≡ 1 [MOD 16] := by
    have h := mod_two_mono (show 4 ≤ K i by unfold K; omega) hw
    have ht := (sw_16 hi 15 0).mul_left w
    rw [mul_one] at ht
    exact ht.symm.trans h
  have hgt : 1 < 2 ^ K i := lt_of_lt_of_le (by decide : 1 < (2:ℕ)^4)
    (Nat.pow_le_pow_right (by decide) (by unfold K; omega))
  obtain ⟨r, hr, he⟩ := add_digit (by decide : 0 < 16) hw (pos_of_one hgt hw)
  refine ⟨r, ?_⟩
  rw [show K (i+2) = K i + 4 by unfold K; omega, pow_add]
  have hs := sw_mod hi 15 r
  rw [min_eq_right (by omega : r ≤ 15)] at hs
  refine ((hs.mul_left w).trans ?_).trans he
  rw [mul_add, mul_left_comm w (2 ^ K i)]
  simpa only [one_mul] using ((h16.mul_right r).mul_left' (2 ^ K i)).add_left (w * sw i 15 0)

/- The initial G factors allow a choice of one binary digit per row. -/

lemma lift_G {i w : ℕ} (hi : 5 ≤ i) (hw : w ≡ 1 [MOD 2 ^ (i+2)]) :
    ∃ e : ℕ, 0 < e ∧ e ∣ G i ∧ e ≡ 1 [MOD B] ∧ w*e ≡ 1 [MOD 2 ^ (i+1+2)] := by
  have h2 : w ≡ 1 [MOD 2] := mod_two_mono (show 1 ≤ i+2 by omega) hw
  have hgt : 1 < 2 ^ (i+2) := lt_of_lt_of_le (by decide : 1 < (2:ℕ)^1)
    (Nat.pow_le_pow_right (by decide) (by omega))
  obtain ⟨r, hr, he⟩ := add_digit (by decide : 0 < 2) hw (pos_of_one hgt hw)
  rw [show i+1+2 = i+2+1 by omega, pow_succ 2 (i+2)]
  rcases (show r = 0 ∨ r = 1 by omega) with rfl | rfl
  · refine ⟨1, by decide, one_dvd _, Nat.ModEq.rfl, ?_⟩
    simpa only [mul_zero, add_zero, mul_one] using he
  · refine ⟨G i, Tpos _, dvd_refl _, Tone (Xdvd hi), ?_⟩
    rw [mul_one] at he
    refine (((Gbit (by omega : 3 ≤ i)).mul_left w).trans ?_).trans he
    rw [mul_add, mul_one, mul_comm w (2^(i+2))]
    simpa only [mul_one] using (h2.mul_left' (2^(i+2))).add_left w

lemma small_bits {l p w : ℕ} (hl : 5 ≤ l) (hp : l ≤ p)
    (hw : w ≡ 1 [MOD 2 ^ (l+2)]) :
    ∃ z : ℕ, 0 < z ∧ z ∣ ∏ i ∈ Ico l p, G i ∧ z ≡ 1 [MOD B] ∧
      w*z ≡ 1 [MOD 2 ^ (p+2)] := by
  induction p, hp using Nat.le_induction with
  | base => exact ⟨1, by decide, one_dvd _, Nat.ModEq.rfl, by simpa only [mul_one]⟩
  | succ p hp ih =>
    obtain ⟨z, hz, hd, hb, hm⟩ := ih
    obtain ⟨e, he, hed, heb, hem⟩ := lift_G (hl.trans hp) hm
    rw [prod_Ico_succ_top hp]
    exact ⟨z*e, Nat.mul_pos hz he, mul_dvd_mul hd hed, ones_mul hb heb,
      by rw [← mul_assoc]; exact hem⟩

def reserve (l h : ℕ) : ℕ :=
  (∏ i ∈ Ico l (J l), G i) * ∏ i ∈ Ico l h, C i

lemma reserve_pair {l h : ℕ} (hlh : l ≤ h) :
    reserve l (h+2) = reserve l h * (C h * C (h+1)) := by
  unfold reserve
  rw [prod_Ico_succ_top (by omega : l ≤ h+1), prod_Ico_succ_top hlh]
  ring

/- The center d is chosen before the multiplier u. The first K l bits of u
fix the small G factors, and the remaining bits are handled by switches. -/

def Center (l h w : ℕ) : Prop :=
  ∃ d : ℝ, ∀ u : ℕ, u ≡ w [MOD 2 ^ K l] →
    ∃ z : ℕ, 0 < z ∧ z ∣ reserve l h ∧ z ≡ 1 [MOD B] ∧
      u*z ≡ 1 [MOD 2 ^ K h] ∧ |lg z - d| ≤ 80 * (err l - err h)

lemma center_base {l w : ℕ} (hl : 5 ≤ l) (hw : w ≡ 1 [MOD 2 ^ (l+2)]) :
    Center l l w := by
  obtain ⟨z, hz, hd, hb, hm⟩ := small_bits hl (show l ≤ J l by unfold J; omega) hw
  refine ⟨lg z, fun u hu => ⟨z, hz, dvd_mul_of_dvd_left hd _, hb, ?_, by simp⟩⟩
  refine (hu.mul_right z).trans ?_
  rwa [KJ]

lemma center_step {l h w : ℕ} (hl : 5 ≤ l) (hlh : l ≤ h)
    (hc : Center l h (w * sw h 15 0)) : Center l (h+2) w := by
  have hh : 5 ≤ h := hl.trans hlh
  obtain ⟨d, hd⟩ := hc
  refine ⟨d + lg (sw h 15 0), ?_⟩
  intro u hu
  obtain ⟨z, hz, hzD, hzB, hzm, hzd⟩ := hd _ (hu.mul_right (sw h 15 0))
  rw [mul_right_comm u] at hzm
  obtain ⟨r, hr⟩ := lift_sw (by omega : 3 ≤ h) hzm
  rw [reserve_pair hlh]
  refine ⟨z * sw h 15 r, Nat.mul_pos hz (sw_pos ..), mul_dvd_mul hzD (sw_dvd ..),
      ones_mul hzB (sw_B hh ..), by rwa [← mul_assoc], ?_⟩
  rw [lg_mul hz (sw_pos ..)]
  have he := sw_gap h 15 r
  norm_num at he
  rw [abs_le] at hzd he ⊢
  constructor <;> linarith [err_step h, err_step (h+1)]

lemma centers {l : ℕ} (hl : 5 ≤ l) (n w : ℕ) (hw : w ≡ 1 [MOD 2 ^ (l+2)]) :
    Center l (l + 2*n) w := by
  induction n generalizing w with
  | zero => simpa using center_base hl hw
  | succ n ih =>
    let h := l + 2*n
    have hlh : l ≤ h := Nat.le_add_right ..
    rw [show l + 2*(n+1) = h+2 by unfold h; omega]
    apply center_step hl hlh
    exact ih _ (ones_mul hw (mod_two_mono (by omega : l+2 ≤ h+2)
      (sw_one (by omega : 3 ≤ h) 15 0)))

/- All selected products are divisors of a common number 3^(2^a * B) - 1. -/

def pool (a : ℕ) : ℕ :=
  (∏ i ∈ Ico 0 a, F i) * (∏ i ∈ Ico 0 a, G i) * ∏ i ∈ Ico 0 a, C i

lemma pool_dvd (a : ℕ) : pool a ∣ X a ^ B - 1 := by
  induction a with
  | zero => simp [pool]
  | succ a ih =>
    have hf : X (a+1) ^ B - 1 = (X a ^ B - 1) * (X a ^ B + 1) := by
      rw [Xsq, ← pow_mul, mul_comm 2 B, pow_mul]
      simpa only [one_pow, mul_comm] using Nat.sq_sub_sq (X a ^ B) 1
    have hp : pool (a+1) = pool a * (F a * G a * C a) := by
      unfold pool
      rw [prod_Ico_succ_top (Nat.zero_le _) F, prod_Ico_succ_top (Nat.zero_le _) G,
        prod_Ico_succ_top (Nat.zero_le _) C]
      ring
    rw [hf, hp, ← row_fact]
    exact mul_dvd_mul ih (mul_dvd_mul (mul_dvd_mul (dvd_mul_left _ _) dvd_rfl) dvd_rfl)

lemma together {l h a c f g z : ℕ} (hha : h ≤ a)
    (hja : J l + 1 + c ≤ a) (hf : f ∣ ∏ i ∈ Ico (J l + 1) (J l + 1 + c), F i)
    (hg : g ∣ ∏ i ∈ Ico (J l) a, G i) (hz : z ∣ reserve l h) :
    f*g*z ∣ X a ^ B - 1 := by
  have hj : l ≤ J l := by unfold J; omega
  have hf' := hf.trans (prod_dvd_prod_of_subset _ (Ico 0 a) F
    (Ico_subset_Ico (Nat.zero_le _) hja))
  have hg' : g * (∏ i ∈ Ico l (J l), G i) ∣ ∏ i ∈ Ico 0 a, G i := by
    rw [mul_comm]
    refine (mul_dvd_mul (dvd_refl _) hg).trans ?_
    rw [prod_Ico_consecutive G hj (by omega : J l ≤ a)]
    exact prod_dvd_prod_of_subset _ _ _ (Ico_subset_Ico (Nat.zero_le _) le_rfl)
  have hc : (∏ i ∈ Ico l h, C i) ∣ ∏ i ∈ Ico 0 a, C i :=
    prod_dvd_prod_of_subset _ _ _ (Ico_subset_Ico (Nat.zero_le _) hha)
  apply dvd_trans _ (pool_dvd a)
  refine (mul_dvd_mul (dvd_refl _) hz).trans ?_
  unfold reserve
  rw [← mul_assoc, mul_assoc f g]
  exact mul_dvd_mul (mul_dvd_mul hf' hg') hc

noncomputable def span (h : ℕ) : ℝ := (2:ℝ)^(2*h) * lg 3
noncomputable def unitLog (j : ℕ) : ℝ := (2:ℝ)^(j+1) * lg 3

lemma lg3pos : 0 < lg 3 := Real.log_pos (by norm_num)
lemma lg2pos : 0 < lg 2 := Real.log_pos (by norm_num)
lemma span_pos (h : ℕ) : 0 < span h := by
  unfold span
  exact mul_pos (by positivity) lg3pos

lemma unit_pos (j : ℕ) : 0 < unitLog j := by
  unfold unitLog
  exact mul_pos (by positivity) lg3pos

lemma lg_X (i : ℕ) : lg (X i) = (2:ℝ)^i * lg 3 := by
  rw [X, lg_pow]
  norm_num

lemma lg_cap {h z : ℕ} (hh : 64 ≤ h) (hz : 0 < z) (hd : z ∣ X h ^ B - 1) :
    lg z ≤ span h := by
  have ht : 1 < X h ^ B := lt_of_lt_of_le
    (lt_of_lt_of_le (by decide : 1 < 3) (Xlarge h)) (Nat.le_self_pow Bpos.ne' _)
  have hzb := (Nat.le_of_dvd (by omega : 0 < X h ^ B - 1) hd).trans (Nat.sub_le _ _)
  refine (lg_mono hz hzb).trans ?_
  rw [lg_pow, lg_X, span, two_mul, pow_add, ← mul_assoc]
  have hb : (B:ℝ) ≤ (2:ℝ)^h := by
    exact_mod_cast Bsmall.trans (Nat.pow_le_pow_right (by decide) hh)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hb (by positivity)) lg3pos.le

lemma prepare {l n : ℕ} (hl : 64 ≤ l) (hh : J l + 1 ≤ l + 2*n) :
    ∃ d : ℝ, 0 ≤ d ∧ d ≤ span (l + 2*n) ∧
      ∀ u : ℕ, u ≡ 1 [MOD 2 ^ K l] →
        ∃ z : ℕ, 0 < z ∧ z ∣ reserve l (l + 2*n) ∧ z ≡ 1 [MOD B] ∧
          u*z ≡ 1 [MOD 2 ^ K (l + 2*n)] ∧ |lg z - d| ≤ 160 * err l := by
  obtain ⟨d, hd⟩ := centers (by omega : 5 ≤ l) n 1 Nat.ModEq.rfl
  obtain ⟨v, hv, hvd, _, _, hve⟩ := hd 1 Nat.ModEq.rfl
  have hvc : v ∣ X (l + 2*n) ^ B - 1 := by
    simpa only [one_mul] using together le_rfl
      (show J l + 1 + 0 ≤ l + 2*n from hh) (one_dvd _) (one_dvd _) hvd
  refine ⟨lg v, lg_nn hv, lg_cap (by omega) hv hvc, ?_⟩
  intro u hu
  obtain ⟨z, hz, hzd, hzb, hzm, hze⟩ := hd u hu
  refine ⟨z, hz, hzd, hzb, hzm, ?_⟩
  rw [abs_le] at hve hze ⊢
  constructor <;> linarith [err_pos (l+2*n)]

lemma Ggap (i : ℕ) : |lg (G i) - unitLog i| ≤ 2 * err i := by
  have hx : 1 ≤ X i := le_trans (by decide) (Xlarge i)
  have ht := Tadd hx
  have h : 2^i * (X i)^2 ≤ 2^i * T (X i) + 2 * T (X i) := by
    have hm : 2^i * X i ≤ (X i)^2 := by
      rw [sq]
      exact Nat.mul_le_mul_right _ (Xlower i)
    have hb := Tbig hx
    calc
      _ ≤ 2^i * ((X i)^2 + 1) := Nat.mul_le_mul_left _ (Nat.le_succ _)
      _ = 2^i * T (X i) + 2^i * X i := by rw [← ht, mul_add]
      _ ≤ _ := Nat.add_le_add_left (hm.trans hb) _
  have hu : unitLog i = lg (X i ^ 2) := by rw [← Xsq, lg_X, unitLog]
  rw [hu, abs_sub_comm, G]
  simpa only [Nat.cast_ofNat] using lg_gap 2 (Tpos (X i)) (by omega : T (X i) ≤ (X i)^2) h

lemma Fgap (i : ℕ) : |lg (F i) - ((2:ℝ)^i * lg 3 - lg 2)| ≤ err i := by
  have hx : 0 < X i := lt_of_lt_of_le (by decide) (Xlarge i)
  have hf : 0 < F i := lt_trans (by decide) (Fgt i)
  have h := lg_gap (i := i) 1 hx (show X i ≤ X i + 1 by omega) (by
    rw [mul_add, one_mul, mul_one]
    exact Nat.add_le_add_left (Xlower i) _)
  rw [← twoF, lg_mul (by decide) hf, lg_X, Nat.cast_one, one_mul] at h
  rw [show lg (F i) - ((2:ℝ)^i * lg 3 - lg 2) = lg 2 + lg (F i) - 2^i * lg 3 by ring]
  exact h

lemma unit_shift {j a : ℕ} (h : j ≤ a) :
    (2:ℝ)^(a-j) * unitLog j = unitLog a := by
  unfold unitLog
  rw [← mul_assoc, ← pow_add, show a-j+(j+1) = a+1 by omega]

def Binary (j a m : ℕ) : Prop :=
  ∃ g : ℕ, 0 < g ∧ g ∣ ∏ i ∈ Ico j a, G i ∧ g ≡ 1 [MOD B] ∧
    g ≡ 1 [MOD 2 ^ (j+2)] ∧ |lg g - (m:ℝ) * unitLog j| ≤ 4*(err j - err a)

lemma binary {j a m : ℕ} (hj : 5 ≤ j) (ha : j ≤ a) (hm : m < 2 ^ (a-j)) :
    Binary j a m := by
  induction a, ha using Nat.le_induction generalizing m with
  | base =>
    rw [Nat.sub_self, pow_zero] at hm
    have hm0 : m = 0 := by omega
    refine ⟨1, by decide, one_dvd _, Nat.ModEq.rfl, Nat.ModEq.rfl, ?_⟩
    simp [hm0, lg]
  | succ a ha ih =>
    rw [show a+1-j = a-j+1 by omega, pow_succ] at hm
    by_cases h : m < 2 ^ (a-j)
    · obtain ⟨g, hg, hd, hb, hc, he⟩ := ih h
      refine ⟨g, hg, ?_, hb, hc, ?_⟩
      · rw [prod_Ico_succ_top ha]
        exact dvd_mul_of_dvd_left hd _
      · linarith [err_mono (Nat.le_succ a)]
    · obtain ⟨g, hg, hd, hb, hc, he⟩ := ih (show m - 2^(a-j) < 2^(a-j) by omega)
      have hga : G a ≡ 1 [MOD 2 ^ (j+2)] :=
        mod_two_mono (by omega : j+2 ≤ a+2) (Tmod (Xone (by omega)))
      refine ⟨g * G a, Nat.mul_pos hg (Tpos _), ?_, ones_mul hb (Tone (Xdvd (hj.trans ha))),
        ones_mul hc hga, ?_⟩
      · rw [prod_Ico_succ_top ha]
        exact mul_dvd_mul hd dvd_rfl
      · have hcast : (m:ℝ) = ↑(m - 2^(a-j)) + (2:ℝ)^(a-j) := by
          exact_mod_cast (Nat.sub_add_cancel (le_of_not_gt h)).symm
        rw [hcast, add_mul, unit_shift ha, lg_mul hg (show 0 < G a from Tpos _)]
        have he' := Ggap a
        rw [abs_le] at he he' ⊢
        constructor <;> linarith [err_step a]

/- The F factors provide the irrational translations of the binary grid. -/

def pack (j c : ℕ) : ℕ := ∏ i ∈ Ico (j+1) (j+1+c), F i

lemma pack_zero (j : ℕ) : pack j 0 = 1 := by simp [pack]

lemma pack_succ (j c : ℕ) : pack j (c+1) = pack j c * F (j+1+c) := by
  unfold pack
  rw [← add_assoc (j+1) c 1, prod_Ico_succ_top (Nat.le_add_right ..)]

lemma pack_pos (j c : ℕ) : 0 < pack j c := by
  apply Finset.prod_pos
  exact fun i _ => lt_trans (by decide) (Fgt i)

lemma pack_two {j : ℕ} (hj : 5 ≤ j) (c : ℕ) : pack j c ≡ 1 [MOD 2 ^ (j+2)] := by
  induction c with
  | zero => rw [pack_zero]
  | succ c ih =>
    rw [pack_succ]
    exact ones_mul ih (mod_two_mono (by omega : j+2 ≤ j+1+c+1) (Fone (by omega)))

lemma pack_B {j : ℕ} (hj : 5 ≤ j) (c : ℕ) : 2^c * pack j c ≡ 1 [MOD B] := by
  induction c with
  | zero => rw [pack_zero, pow_zero, one_mul]
  | succ c ih =>
    have he : 2 * F (j+1+c) ≡ 1 [MOD B] := by
      rw [twoF, Nat.add_modEq_right_iff]
      exact Xdvd (by omega)
    rw [pack_succ, pow_succ, mul_mul_mul_comm]
    exact ones_mul ih he

lemma Bcoprime : Nat.Coprime 2 B := by
  rw [Nat.coprime_two_left, B]
  exact (by decide : Odd (3:ℕ)).mul ((by decide : Odd (9:ℕ)).pow)

def stride : ℕ := 3^30 * 2

lemma stride_ge : 2 ≤ stride := by decide

lemma period_general {p d c : ℕ} (hp : p.Prime) (h2 : Nat.Coprime 2 p)
    (h : p^d * (p-1) ∣ c) : 2^c ≡ 1 [MOD p^(d+1)] := by
  have hpow := Nat.ModEq.pow_totient (h2.pow_right (d+1))
  rw [Nat.totient_prime_pow_succ hp d] at hpow
  obtain ⟨m, hm⟩ := h
  rw [hm, pow_mul]
  exact one_pow_mod hpow m

lemma pack_one {j c : ℕ} (hj : 5 ≤ j) (hc : stride ∣ c) : pack j c ≡ 1 [MOD B] := by
  have hu : 2^c ≡ 1 [MOD B] :=
    period_general (d := 30) Nat.prime_three (by decide) hc
  simpa only [one_mul] using (hu.symm.mul_right (pack j c)).trans (pack_B hj c)

lemma pack_composite {j c v : ℕ} (hc : 2 ≤ c) (hv : 0 < v) (hd : pack j c ∣ v) :
    1 < v ∧ ¬ v.Prime := by
  have ht : pack j 2 ∣ v := by
    refine dvd_trans ?_ hd
    exact prod_dvd_prod_of_subset _ _ F (Ico_subset_Ico le_rfl (by omega))
  rw [pack_succ, pack_succ, pack_zero, one_mul] at ht
  have hgt := Fgt (j+1+0)
  have hlt : F (j+1+0) < v := by
    have h := Nat.le_of_dvd hv ht
    nlinarith [Fgt (j+1+1)]
  exact ⟨lt_trans hgt hlt,
    Nat.not_prime_of_dvd_of_lt (dvd_of_mul_right_dvd ht) hgt hlt⟩

lemma pack_gap (j c : ℕ) :
    |lg (pack j c) - (((2:ℝ)^c - 1)*unitLog j - (c:ℝ)*lg 2)| ≤
      2 * (err (j+1) - err (j+1+c)) := by
  induction c with
  | zero => simp [pack_zero, lg]
  | succ c ih =>
    have h := Fgap (j+1+c)
    have hf : 0 < F (j+1+c) := lt_trans (by decide) (Fgt _)
    rw [show (2:ℝ)^(j+1+c) * lg 3 = 2^c * unitLog j by
      rw [unitLog, ← mul_assoc, ← pow_add, add_comm c]] at h
    rw [pack_succ, lg_mul (pack_pos ..) hf, pow_succ, Nat.cast_succ, ← add_assoc (j+1) c 1]
    rw [abs_le] at h ih ⊢
    constructor <;> linarith [err_step (j+1+c)]

/- A finite set of admissible F counts approximates every translation of the grid. -/

lemma log_irr : Irrational (lg 3 / lg 2) := by
  rintro ⟨r, hr⟩
  have hpos : 0 < r := by
    have hrp : 0 < (r:ℝ) := hr.symm ▸ div_pos lg3pos lg2pos
    exact_mod_cast hrp
  have hnum : 0 < r.num := Rat.num_pos.mpr hpos
  have hd : 0 < (r.den:ℝ) := by exact_mod_cast r.den_pos
  rw [Rat.cast_def] at hr
  have he := (div_eq_div_iff hd.ne' lg2pos.ne').mp hr
  have he' : lg (3^r.den) = lg (2^r.num.toNat) := by
    rw [lg_pow, lg_pow, ← Int.cast_natCast (R := ℝ) r.num.toNat, Int.toNat_of_nonneg hnum.le]
    linarith
  have hnat : (3:ℕ)^r.den = 2^r.num.toNat := by
    have hh := Real.log_injOn_pos (show (0:ℝ) < ↑((3:ℕ)^r.den) by positivity)
      (show (0:ℝ) < ↑((2:ℕ)^r.num.toNat) by positivity) he'
    exact_mod_cast hh
  have hdv : 3 ∣ (2:ℕ)^r.num.toNat := hnat ▸ dvd_pow_self 3 r.den_pos.ne'
  exact (by decide : ¬ (3:ℕ) ∣ 2) (Nat.prime_three.dvd_of_dvd_pow hdv)

lemma grid_irr (j : ℕ) : Irrational (unitLog j / ((stride:ℝ) * lg 2)) := by
  have hs : stride ≠ 0 := by have := stride_ge; omega
  have h := (log_irr.natCast_mul (show (2:ℕ)^(j+1) ≠ 0 by positivity)).div_natCast hs
  push_cast at h
  unfold unitLog
  convert h using 1
  ring

lemma near_zero {u v e : ℝ} (hi : Irrational (u / v)) (he : 0 < e) :
    ∃ p q : ℤ, 0 < (p:ℝ)*u + (q:ℝ)*v ∧ (p:ℝ)*u + (q:ℝ)*v < e := by
  have h := dense_addSubgroupClosure_pair_iff.mpr hi
  rw [show ({u,v} : Set ℝ) = {u} ∪ {v} by
    ext x
    simp only [Set.mem_insert_iff, Set.mem_union, Set.mem_singleton_iff],
    AddSubgroup.closure_union,
    ← AddSubgroup.zmultiples_eq_closure, ← AddSubgroup.zmultiples_eq_closure] at h
  obtain ⟨x, hx, hx'⟩ := h.exists_between he
  obtain ⟨a, ha, b, hb, hab⟩ := AddSubgroup.mem_sup.mp hx
  obtain ⟨p, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp ha
  obtain ⟨q, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hb
  refine ⟨p, q, ?_⟩
  rw [← hab, zsmul_eq_mul, zsmul_eq_mul] at hx'
  exact hx'

lemma tile {u : ℝ} (hu : 0 < u) (x : ℝ) :
    ∃ r : ℤ, 0 ≤ x - (r:ℝ)*u ∧ x - (r:ℝ)*u < u := by
  refine ⟨⌊x / u⌋, ?_, ?_⟩
  · exact sub_nonneg.mpr ((le_div_iff₀ hu).mp (Int.floor_le _))
  · have h := (div_lt_iff₀ hu).mp (Int.lt_floor_add_one (x / u))
    linarith

/- Choose a small positive step d = p*u + q*v. After reducing modulo u,
at most N steps suffice. The initial translation b*v makes every resulting
coefficient of minus v positive and bounded independently of the target. -/

lemma uniform_grid {u v e : ℝ} (hu : 0 < u) (hi : Irrational (u / v)) (he : 0 < e) :
    ∃ C : ℕ, ∀ y : ℝ, ∃ (r : ℤ) (s : ℕ), 1 ≤ s ∧ s ≤ C ∧
      |(r:ℝ)*u - (s:ℝ)*v - y| ≤ e := by
  obtain ⟨p, q, hd, hde⟩ := near_zero hi he
  let d := (p:ℝ)*u + (q:ℝ)*v
  obtain ⟨N, hN⟩ := exists_nat_gt (u/d)
  have huN : u < (N:ℝ)*d := (div_lt_iff₀ hd).mp hN
  let b := N * q.natAbs + 1
  refine ⟨2*b, ?_⟩
  intro y
  obtain ⟨r, hw0, hwu⟩ := tile hu (y + (b:ℝ)*v)
  let w := y + (b:ℝ)*v - (r:ℝ)*u
  let k := ⌊w/d⌋₊
  have hk : (k:ℝ)*d ≤ w :=
    (le_div_iff₀ hd).mp (Nat.floor_le (div_nonneg hw0 hd.le))
  have hk' : w < ((k:ℝ)+1)*d := (div_lt_iff₀ hd).mp (Nat.lt_floor_add_one _)
  have hkN : k ≤ N := by
    have hlt : (k:ℝ) < N := lt_of_mul_lt_mul_right
      (lt_of_le_of_lt hk (lt_trans hwu huN)) hd.le
    exact_mod_cast hlt.le
  have hq : |(k:ℤ) * q| ≤ (b:ℤ) - 1 := by
    rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg k), ← Int.natCast_natAbs]
    have h := Nat.mul_le_mul_right q.natAbs hkN
    unfold b
    omega
  rw [abs_le] at hq
  let s := ((b:ℤ) - k*q).toNat
  have hs : (s:ℤ) = (b:ℤ) - k*q := Int.toNat_of_nonneg (by omega)
  refine ⟨r + k*p, s, by omega, by omega, ?_⟩
  have eq : ((r + k*p:ℤ):ℝ)*u - (s:ℝ)*v - y = (k:ℝ)*d - w := by
    have hsr : (s:ℝ) = (b:ℝ) - (k:ℝ)*q := by exact_mod_cast hs
    rw [hsr]
    push_cast
    unfold w d
    ring
  rw [eq, abs_le]
  change d < e at hde
  constructor <;> linarith

lemma mesh (j : ℕ) {e : ℝ} (he : 0 < e) :
    ∃ C : ℕ, ∀ y : ℝ, ∃ (r : ℤ) (c : ℕ), 2 ≤ c ∧ c ≤ C ∧ stride ∣ c ∧
      |(r:ℝ)*unitLog j - (c:ℝ)*lg 2 - y| ≤ e := by
  obtain ⟨N, hn⟩ := uniform_grid (unit_pos j) (grid_irr j) he
  refine ⟨stride*N, ?_⟩
  intro y
  obtain ⟨r, s, h1, h2, h3⟩ := hn y
  refine ⟨r, stride*s, stride_ge.trans (Nat.le_mul_of_pos_right _ h1),
    Nat.mul_le_mul_left _ h2, dvd_mul_right _ _, ?_⟩
  rw [Nat.cast_mul, mul_comm (stride:ℝ) (s:ℝ), mul_assoc (s:ℝ)]
  exact h3

lemma fermat {a v : ℕ} (ha : 1 ≤ a) (hv : 1 < v) (hd : v ∣ X a ^ B - 1)
    (hb : v ≡ 1 [MOD B]) (h2 : v ≡ 1 [MOD 2 ^ a]) :
    Odd v ∧ 3 ^ (v - 1) % v = 1 := by
  have hM := (Nat.modEq_and_modEq_iff_modEq_mul (Bcoprime.pow_left a)).mp ⟨h2, hb⟩
  have hM' : 2^a * B ∣ v-1 := hM.symm.dvd'
  have hd' : 3 ^ (2^a * B) ≡ 1 [MOD v] := by
    rw [pow_mul]
    exact (Nat.modEq_of_dvd' (one_le_pow₀ (le_trans (by decide) (Xlarge a))) hd).symm
  obtain ⟨k, hk⟩ := hM'
  constructor
  · exact Nat.odd_iff.mpr (mod_two_mono ha h2)
  · rw [hk, pow_mul]
    exact Eq.trans (one_pow_mod hd' k) (Nat.mod_eq_of_lt hv)

def GridPoint (l h : ℕ) (d : ℝ) : Prop :=
  ∀ m c : ℕ, m < 2 ^ (K h - J l) → 2 ≤ c → stride ∣ c → J l + 1 + c ≤ K h →
  ∃ v : ℕ, (Odd v ∧ 1 < v ∧ ¬v.Prime ∧ 3 ^ (v-1) % v = 1) ∧
    |lg v - (d + ((m:ℝ) + (2:ℝ)^c - 1)*unitLog (J l) - (c:ℝ)*lg 2)| ≤ 166 * err l

lemma grid_points {l n : ℕ} (hl : 64 ≤ l) (hh : J l + 1 ≤ l + 2*n) :
    ∃ d : ℝ, 0 ≤ d ∧ d ≤ span (l + 2*n) ∧ GridPoint l (l + 2*n) d := by
  let h := l + 2*n
  have hja : J l ≤ K h := by unfold h K J; omega
  have hj : 5 ≤ J l := by unfold J; omega
  obtain ⟨d, hd0, hd1, hd⟩ := prepare hl hh
  refine ⟨d, hd0, hd1, ?_⟩
  intro m c hm hc hc' hjc
  obtain ⟨g, hg, hgd, hgb, hgt, hge⟩ := binary hj hja hm
  have hft : pack (J l) c * g ≡ 1 [MOD 2 ^ K l] := by
    rw [KJ]
    exact ones_mul (pack_two hj c) hgt
  obtain ⟨z, hz, hzd, hzb, hzt, hze⟩ := hd _ hft
  let v := pack (J l) c * g * z
  have hv : 0 < v := Nat.mul_pos (Nat.mul_pos (pack_pos ..) hg) hz
  have hdv : pack (J l) c ∣ v := dvd_mul_of_dvd_left (dvd_mul_right ..) _
  obtain ⟨hv1, hvp⟩ := pack_composite hc hv hdv
  have hvb : v ≡ 1 [MOD B] := ones_mul (ones_mul (pack_one hj hc') hgb) hzb
  have hvd : v ∣ X (K h) ^ B - 1 :=
    together (show h ≤ K h by unfold K; omega) hjc (dvd_refl _) hgd hzd
  obtain ⟨hvo, hvf⟩ := fermat (show 1 ≤ K h by unfold K; omega) hv1 hvd hvb hzt
  refine ⟨v, ⟨hvo, hv1, hvp, hvf⟩, ?_⟩
  have hfe := pack_gap (J l) c
  unfold v
  rw [lg_mul (Nat.mul_pos (pack_pos ..) hg) hz, lg_mul (pack_pos ..) hg]
  have h1 := err_mono (show l ≤ J l by unfold J; omega)
  have h2 := err_mono (show l ≤ J l + 1 by unfold J; omega)
  rw [abs_le] at hge hfe hze ⊢
  constructor <;> linarith [err_pos (K h), err_pos (J l+1+c)]

/- The size available for binary digits grows faster than the log of the correction. -/

lemma span_shift (l k : ℕ) : span (l + 2*k) = span l * 16^k := by
  unfold span
  rw [show 2*(l + 2*k) = 2*l + 4*k by omega, pow_add, pow_mul (2:ℝ) 4 k]
  norm_num
  ring

lemma unit_span (h : ℕ) : unitLog (K h) = 128 * span h := by
  unfold unitLog K span
  rw [show 2*h+6+1 = 2*h+7 by omega, pow_add]
  ring

lemma scales (l b : ℕ) :
    ∀ᶠ y : ℝ in atTop, ∃ n : ℕ, b ≤ l + 2*n ∧
      2 * span (l + 2*n) ≤ y ∧ y < 32 * span (l + 2*n) := by
  let H := l + 2*b
  have hh : 0 < 2 * span H := mul_pos (by norm_num) (span_pos H)
  filter_upwards [eventually_ge_atTop (2 * span H)] with y hy
  obtain ⟨k, hk, hk'⟩ := exists_nat_pow_near ((one_le_div hh).mpr hy)
    (by norm_num : (1:ℝ) < 16)
  rw [le_div_iff₀ hh] at hk
  rw [div_lt_iff₀ hh, pow_succ] at hk'
  refine ⟨b+k, by omega, ?_⟩
  rw [show l+2*(b+k) = H + 2*k by unfold H; omega, span_shift]
  constructor <;> linarith

lemma fit {j a c : ℕ} {r : ℤ}
    (hja : j ≤ a) (hlo : (2:ℝ)^c * unitLog j ≤ (r:ℝ)*unitLog j)
    (hhi : (r:ℝ)*unitLog j < unitLog a) :
    ∃ m : ℕ, m < 2^(a-j) ∧ (m:ℝ) + (2:ℝ)^c - 1 = r := by
  have hlo' : (2:ℝ)^c ≤ r := le_of_mul_le_mul_right hlo (unit_pos j)
  rw [← unit_shift hja] at hhi
  have hhi' := lt_of_mul_lt_mul_right hhi (unit_pos j).le
  have hl : (2:ℤ)^c ≤ r := by exact_mod_cast hlo'
  have hu : r < (2:ℤ)^(a-j) := by exact_mod_cast hhi'
  have hl' : (2:ℕ)^c ≤ r.toNat := by
    have : ((2:ℕ)^c:ℤ) ≤ r := by exact_mod_cast hl
    omega
  have hu' : r.toNat < 2^(a-j) := by
    have : r < ((2:ℕ)^(a-j):ℤ) := by exact_mod_cast hu
    have := Nat.two_pow_pos (a-j)
    omega
  refine ⟨r.toNat + 1 - 2^c, by have := Nat.two_pow_pos c; omega, ?_⟩
  have hn : 0 ≤ r := le_trans (by positivity) hl
  rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat,
    ← Int.cast_natCast (R := ℝ) r.toNat, Int.toNat_of_nonneg hn]
  ring

lemma cover_scale {l h N : ℕ} {e d y : ℝ} (hn : J l + 1 + N ≤ h)
    (hs : (2:ℝ)^N * unitLog (J l) + (N:ℝ)*lg 2 + e ≤ span h)
    (hy : 2 * span h ≤ y) (hy' : y < 32 * span h)
    (hd : 0 ≤ d) (hd' : d ≤ span h) (hg : GridPoint l h d)
    (hmesh : ∀ x : ℝ, ∃ (r : ℤ) (c : ℕ), 2 ≤ c ∧ c ≤ N ∧ stride ∣ c ∧
      |(r:ℝ)*unitLog (J l) - (c:ℝ)*lg 2 - x| ≤ e) :
    ∃ v : ℕ, (Odd v ∧ 1 < v ∧ ¬v.Prime ∧ 3 ^ (v-1) % v = 1) ∧
      |lg v - y| ≤ 166 * err l + e := by
  obtain ⟨r, c, hc, hcN, hcS, hx⟩ := hmesh (y-d)
  have hja : J l ≤ K h := by unfold K; omega
  have hcN' : (c:ℝ)*lg 2 ≤ (N:ℝ)*lg 2 :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hcN) lg2pos.le
  have hcpos : 0 ≤ (c:ℝ)*lg 2 := mul_nonneg (by positivity) lg2pos.le
  have hpow : (2:ℝ)^c * unitLog (J l) ≤ 2^N * unitLog (J l) :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hcN) (unit_pos _).le
  have hp : 0 ≤ (2:ℝ)^c * unitLog (J l) := mul_nonneg (by positivity) (unit_pos _).le
  rw [abs_le] at hx
  have hlo : (2:ℝ)^c * unitLog (J l) ≤ (r:ℝ)*unitLog (J l) := by linarith
  have hhi : (r:ℝ)*unitLog (J l) < unitLog (K h) := by
    rw [unit_span]
    linarith [span_pos h]
  obtain ⟨m, hm, heq⟩ := fit hja hlo hhi
  obtain ⟨v, hv, hv'⟩ := hg m c hm hc hcS (by unfold K; omega)
  rw [heq, abs_le] at hv'
  refine ⟨v, hv, ?_⟩
  rw [abs_le]
  constructor <;> linarith

lemma err_small {e : ℝ} (he : 0 < e) : ∃ l : ℕ, 64 ≤ l ∧ 166 * err l ≤ e := by
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (166 / e) (show (1:ℝ) < 2 by norm_num)
  refine ⟨max k 64, le_max_right .., ?_⟩
  have h := hk.trans_le (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (le_max_left k 64))
  rw [div_lt_iff₀ he] at h
  unfold err
  rw [← div_eq_mul_one_div, div_le_iff₀ (by positivity)]
  linarith

lemma log_dense {e : ℝ} (he : 0 < e) :
    ∀ᶠ y : ℝ in atTop, ∃ v : ℕ, (Odd v ∧ 1 < v ∧ ¬v.Prime ∧ 3 ^ (v-1) % v = 1) ∧
      |lg v - y| ≤ e := by
  obtain ⟨l, hl, hle⟩ := err_small (half_pos he)
  obtain ⟨N, hmesh⟩ := mesh (J l) (half_pos he)
  let S := (2:ℝ)^N * unitLog (J l) + (N:ℝ)*lg 2 + e/2
  filter_upwards [scales l (J l+1+N), eventually_ge_atTop (32*S)] with y hy hs
  obtain ⟨n, hn, hlow, hhigh⟩ := hy
  have hS : S ≤ span (l+2*n) := by linarith
  obtain ⟨d, hd, hd', hg⟩ := grid_points hl (show J l + 1 ≤ l + 2*n by omega)
  obtain ⟨v, hv, hv'⟩ := cover_scale hn hS hlow hhigh hd hd' hg hmesh
  exact ⟨v, hv, hv'.trans (by linarith)⟩

/- Passage from the distribution on a logarithmic scale to the mean of preceding terms. -/

def LogDense (p : ℕ → Prop) : Prop :=
  ∀ e : ℝ, 0 < e → ∀ᶠ y : ℝ in atTop, ∃ v : ℕ, p v ∧ |lg v - y| ≤ e

lemma infinite_of_log {p : ℕ → Prop} (hp : ∀ v, p v → 0 < v) (hd : LogDense p) :
    (Set.ofPred p).Infinite := by
  apply Set.infinite_of_not_bddAbove
  rw [not_bddAbove_iff]
  intro m
  obtain ⟨y, ⟨v, hv, he⟩, hy⟩ :=
    ((hd 1 (by norm_num)).and (eventually_ge_atTop (lg m + 2))).exists
  refine ⟨v, hv, ?_⟩
  by_contra! h
  rw [abs_le] at he
  linarith [lg_mono (hp v hv) h]

lemma next_le {p : ℕ → Prop} {k v : ℕ} (hv : p v) (h : Nat.nth p k < v) :
    Nat.nth p (k+1) ≤ v := by
  by_contra! hh
  exact (not_le.mpr h) (Nat.le_nth_of_lt_nth_succ hh hv)

open scoped Topology

lemma log_gap_tendsto {p : ℕ → Prop} (hp : ∀ v, p v → 0 < v) (hd : LogDense p) :
    Tendsto (fun k => lg (Nat.nth p (k+2)) - lg (Nat.nth p k)) atTop (𝓝 0) := by
  have hi := infinite_of_log hp hd
  have hmono := Nat.nth_strictMono hi
  have hpos : ∀ k, 0 < Nat.nth p k := fun k => hp _ (Nat.nth_mem_of_infinite hi k)
  have ht : Tendsto (fun k => lg (Nat.nth p k)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hmono.tendsto_atTop)
  refine Metric.tendsto_nhds.mpr ?_
  intro e he
  obtain ⟨Y, hY⟩ := eventually_atTop.1 (hd (e/8) (by positivity))
  filter_upwards [ht.eventually (eventually_ge_atTop Y)] with k hk
  change Y ≤ lg (Nat.nth p k) at hk
  obtain ⟨v, hv, hv'⟩ := hY (lg (Nat.nth p k) + e/4) (by linarith)
  obtain ⟨w, hw, hw'⟩ := hY (lg (Nat.nth p k) + 3*e/4) (by linarith)
  rw [abs_le] at hv' hw'
  have hkv : Nat.nth p k < v := by
    by_contra! h
    linarith [lg_mono (hp _ hv) h]
  have hvw : v < w := by
    by_contra! h
    linarith [lg_mono (hp _ hw) h]
  have hkw := next_le hw (lt_of_le_of_lt (next_le hv hkv) hvw)
  have h1 : lg (Nat.nth p (k+2)) ≤ lg w := lg_mono (hpos _) hkw
  have h0 := lg_mono (hpos k) (hmono.monotone (show k ≤ k+2 by omega))
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (sub_nonneg.mpr h0)]
  linarith

lemma mean_equiv {p : ℕ → Prop} (hp : ∀ v, p v → 0 < v) (hd : LogDense p) :
    Asymptotics.IsEquivalent atTop (fun k : ℕ => (Nat.nth p (k + 2) : ℝ))
      (fun k : ℕ => ((Nat.nth p (k + 1) : ℝ) + (Nat.nth p k : ℝ)) / 2) := by
  have hi := infinite_of_log hp hd
  let a := fun k => (Nat.nth p k:ℝ)
  have hpos : ∀ k, 0 < a k := by
    intro k
    unfold a
    exact_mod_cast hp _ (Nat.nth_mem_of_infinite hi k)
  have hm : Monotone a := by
    intro i j hij
    unfold a
    exact_mod_cast Nat.nth_monotone hi hij
  have hr : Tendsto (fun k => a (k+2) / a k) atTop (𝓝 1) := by
    have ht := (Real.continuous_exp.tendsto 0).comp (log_gap_tendsto hp hd)
    rw [Real.exp_zero] at ht
    refine ht.congr' (Eventually.of_forall ?_)
    intro k
    change Real.exp (Real.log (a (k+2)) - Real.log (a k)) = _
    rw [Real.exp_sub, Real.exp_log (hpos _), Real.exp_log (hpos _)]
  apply Asymptotics.isEquivalent_of_tendsto_one
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hr
  · filter_upwards with k
    change 1 ≤ a (k+2) / ((a (k+1) + a k)/2)
    rw [one_le_div (by linarith [hpos k, hpos (k+1)])]
    linarith [hm (show k ≤ k+1 by omega), hm (show k+1 ≤ k+2 by omega)]
  · filter_upwards with k
    change a (k+2) / ((a (k+1) + a k)/2) ≤ a (k+2) / a k
    exact div_le_div_of_nonneg_left (hpos _).le (hpos _)
      (by linarith [hm (show k ≤ k+1 by omega)])

end A351336

theorem OMA.solution : type_of% @OMA.S_oeis_a351336.main := by
  refine A351336.mean_equiv (p := OMA.S_oeis_a351336.P) ?_ ?_
  · intro v hv
    exact lt_trans (by decide) hv.2.1
  · intro e he
    exact A351336.log_dense he
