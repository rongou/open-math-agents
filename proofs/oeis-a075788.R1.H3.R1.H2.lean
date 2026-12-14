import OMAReductions.R_oeis_a075788_R1_H3_R1
import Mathlib

/-! Elementary consequences of the registered Mordell equation and identities for the
quadratic descent. All variables in the original equation are natural numbers. -/

namespace Mordell82

private theorem eight_table :
    ∀ a b : ZMod 8, a ^ 2 = b ^ 3 + 82 →
      (a = 1 ∨ a = 3 ∨ a = 5 ∨ a = 7) ∧ b = 7 := by
  decide

theorem residues (x y : ℕ) (h : x ^ 2 = y ^ 3 + 82) :
    ((x : ZMod 8) = 1 ∨ (x : ZMod 8) = 3 ∨ (x : ZMod 8) = 5 ∨ (x : ZMod 8) = 7) ∧
    (y : ZMod 8) = 7 := by
  apply eight_table
  simpa only [Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat] using
    congrArg (fun n : ℕ => (n : ZMod 8)) h

theorem unweighted_cube (a b : ℤ) : 3 * a ^ 2 * b + 82 * b ^ 3 ≠ 1 := by
  intro h
  rcases le_or_gt b 0 with hb | hb
  · nlinarith only [h, mul_nonpos_of_nonneg_of_nonpos (sq_nonneg a) hb,
      mul_nonpos_of_nonneg_of_nonpos (sq_nonneg b) hb]
  · have hb1 : 0 ≤ b - 1 := by omega
    have hb2 : 0 ≤ b + 1 := by omega
    nlinarith only [h, hb1, mul_nonneg (sq_nonneg a) hb.le,
      mul_nonneg hb1 (mul_nonneg hb.le hb2)]

def thue (u v : ℤ) : ℤ := u ^ 3 + 3 * u * v ^ 2 - 18 * v ^ 3

theorem positive_unit_coefficient (a b : ℤ) :
    a ^ 3 + 27 * a ^ 2 * b + 246 * a * b ^ 2 + 738 * b ^ 3 =
      thue (a + 9 * b) b := by unfold thue; ring

theorem negative_unit_coefficient (a b : ℤ) :
    a ^ 3 - 27 * a ^ 2 * b + 246 * a * b ^ 2 - 738 * b ^ 3 =
      thue (a - 9 * b) (-b) := by unfold thue; ring


end Mordell82

/-! Integral cubic order in the basis 1, t, t² with t³ = 18 − 3t. -/

namespace Mordell82

structure Cubic where
  a : ℤ
  b : ℤ
  c : ℤ
  deriving DecidableEq, Repr

namespace Cubic

theorem coord_ext {x y : Cubic} (ha : x.a = y.a) (hb : x.b = y.b) (hc : x.c = y.c) : x = y := by
  rcases x with ⟨xa, xb, xc⟩
  rcases y with ⟨ya, yb, yc⟩
  change xa = ya at ha
  change xb = yb at hb
  change xc = yc at hc
  cases ha
  cases hb
  cases hc
  rfl

def product (x y : Cubic) : Cubic :=
  ⟨x.a * y.a + 18 * (x.b * y.c + x.c * y.b),
   x.a * y.b + x.b * y.a - 3 * (x.b * y.c + x.c * y.b) + 18 * x.c * y.c,
   x.a * y.c + x.b * y.b + x.c * y.a - 3 * x.c * y.c⟩

instance : Mul Cubic := ⟨product⟩
instance : One Cubic := ⟨⟨1, 0, 0⟩⟩

@[simp] theorem mul_a (x y : Cubic) :
    (x * y).a = x.a * y.a + 18 * (x.b * y.c + x.c * y.b) := rfl
@[simp] theorem mul_b (x y : Cubic) :
    (x * y).b = x.a * y.b + x.b * y.a - 3 * (x.b * y.c + x.c * y.b) +
      18 * x.c * y.c := rfl
@[simp] theorem mul_c (x y : Cubic) :
    (x * y).c = x.a * y.c + x.b * y.b + x.c * y.a - 3 * x.c * y.c := rfl
@[simp] theorem one_a : (1 : Cubic).a = 1 := rfl
@[simp] theorem one_b : (1 : Cubic).b = 0 := rfl
@[simp] theorem one_c : (1 : Cubic).c = 0 := rfl

instance : CommMonoid Cubic where
  one := 1
  mul := (· * ·)
  mul_assoc x y z := by apply Cubic.coord_ext <;> simp only [mul_a, mul_b, mul_c] <;> ring
  mul_comm x y := by apply Cubic.coord_ext <;> simp only [mul_a, mul_b, mul_c] <;> ring
  one_mul x := by apply Cubic.coord_ext <;> simp
  mul_one x := by apply Cubic.coord_ext <;> simp

def norm (x : Cubic) : ℤ :=
  x.a ^ 3 - 6 * x.a ^ 2 * x.c + 3 * x.a * x.b ^ 2 - 54 * x.a * x.b * x.c +
    9 * x.a * x.c ^ 2 + 18 * x.b ^ 3 + 54 * x.b * x.c ^ 2 + 324 * x.c ^ 3

@[simp] theorem norm_one : norm 1 = 1 := by decide

theorem norm_mul (x y : Cubic) : norm (x * y) = norm x * norm y := by
  simp only [norm, mul_a, mul_b, mul_c]
  ring

def unitSmall : Cubic := ⟨-71, 7, 11⟩
def unitLarge : Cubic := ⟨9577, 2675, 1193⟩

theorem units_inverse : unitSmall * unitLarge = 1 := by decide
theorem unitSmall_norm : norm unitSmall = 1 := by decide
theorem unitLarge_norm : norm unitLarge = 1 := by decide

theorem linear_norm (u v : ℤ) :
    norm ⟨u, -v, 0⟩ = u ^ 3 + 3 * u * v ^ 2 - 18 * v ^ 3 := by
  simp only [norm]
  ring

/-- Integration of the archimedean unit classification and the finite/29-adic lift. -/
theorem thue_unique_of_unit_certificates
    (hclass : ∀ z : Cubic, norm z = 1 → ∃ n : ℕ, z = unitSmall ^ n ∨ z = unitLarge ^ n)
    (hsmall : ∀ n : ℕ, (unitSmall ^ n).c = 0 → n = 0)
    (hlarge : ∀ n : ℕ, (unitLarge ^ n).c = 0 → n = 0)
    (u v : ℤ) (h : u ^ 3 + 3 * u * v ^ 2 - 18 * v ^ 3 = 1) : u = 1 ∧ v = 0 := by
  obtain ⟨n, he | he⟩ := hclass ⟨u, -v, 0⟩ ((linear_norm u v).trans h)
  · have hn := hsmall n (by rw [← he])
    subst n
    rw [pow_zero] at he
    have ha := congrArg Cubic.a he
    have hb := congrArg Cubic.b he
    change u = 1 at ha
    change -v = 0 at hb
    exact ⟨ha, by omega⟩
  · have hn := hlarge n (by rw [← he])
    subst n
    rw [pow_zero] at he
    have ha := congrArg Cubic.a he
    have hb := congrArg Cubic.b he
    change u = 1 at ha
    change -v = 0 at hb
    exact ⟨ha, by omega⟩

end Cubic
end Mordell82

/-! Fundamental positive norm-one unit in the order Z[t] for t³+3t=18. -/

namespace Mordell82.Cubic

private def value (t : ℝ) (z : Cubic) : ℝ :=
  (z.a : ℝ) + (z.b : ℝ)*t + (z.c : ℝ)*t^2

private theorem value_mul (t : ℝ) (ht : t^3 + 3*t = 18) (z w : Cubic) :
    value t (z*w) = value t z * value t w := by
  simp only [value, mul_a, mul_b, mul_c]
  push_cast
  linear_combination -((z.c:ℝ)*w.c*t + (z.b:ℝ)*w.c + (z.c:ℝ)*w.b) * ht

private theorem value_one (t : ℝ) : value t 1 = 1 := by simp [value]

private theorem value_pow (t : ℝ) (ht : t^3 + 3*t = 18) (z : Cubic) (n : ℕ) :
    value t (z^n) = (value t z)^n := by
  induction n with
  | zero => simp [value_one]
  | succ n ih => rw [pow_succ, value_mul t ht, ih, pow_succ]

private theorem norm_pow_eq_one {z : Cubic} (h : norm z = 1) (n : ℕ) :
    norm (z^n) = 1 := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, norm_mul, ih, h, one_mul]

private theorem arch_identity (a b c t : ℝ) (ht : t^3+3*t=18) :
    (a+b*t+c*t^2)*((2*a-b*t-c*(t^2+6))^2 +
      (3*t^2+12)*(b-c*t)^2) =
    4*(a^3-6*a^2*c+3*a*b^2-54*a*b*c+9*a*c^2+18*b^3+54*b*c^2+324*c^3) := by
  linear_combination (4*c^3*t^3+12*c^3*t-12*a*b*c+4*b^3+12*b*c^2+72*c^3)*ht

/-- On the upper half of the reduced window, only 81 integral triples remain. -/
private theorem singleton_upper_box :
    ∀ i : Fin 9, ∀ j : Fin 3, ∀ h : Fin 3,
      let c : ℤ := i.val
      let b : ℤ := 2*c+(j.val : ℤ)
      let a : ℤ := 8*c+(h.val : ℤ)-1
      norm ⟨a,b,c⟩ = 1 → (⟨a,b,c⟩ : Cubic) = 1 := by
  decide +kernel

private theorem upper_box {a b c : ℤ} (hn : norm ⟨a,b,c⟩ = 1)
    (hc0 : 0 ≤ c) (hc8 : c ≤ 8) (hk0 : 0 ≤ b-2*c) (hk2 : b-2*c ≤ 2)
    (hl0 : -1 ≤ a-8*c) (hl1 : a-8*c ≤ 1) : (⟨a,b,c⟩ : Cubic) = 1 := by
  let i : Fin 9 := ⟨c.toNat, by omega⟩
  let j : Fin 3 := ⟨(b-2*c).toNat, by omega⟩
  let h : Fin 3 := ⟨(a-8*c+1).toNat, by omega⟩
  have hi : (i.val : ℤ) = c := by dsimp [i]; omega
  have hj : (j.val : ℤ) = b-2*c := by dsimp [j]; omega
  have hh : (h.val : ℤ) = a-8*c+1 := by dsimp [h]; omega
  have test := singleton_upper_box i j h
  dsimp only at test
  rw [hi, hj, hh, show 2*c+(b-2*c)=b by ring,
    show 8*c+(a-8*c+1)-1=a by ring] at test
  exact test hn

private def adjugate (z : Cubic) : Cubic :=
  ⟨(z.a-3*z.c)^2-18*z.b*z.c+3*z.b^2,
   -z.a*z.b+18*z.c^2, z.b^2-z.a*z.c+3*z.c^2⟩

private theorem mul_adjugate {z : Cubic} (hn : norm z = 1) : z*adjugate z = 1 := by
  apply Cubic.coord_ext
  · rw [mul_a, one_a, ← hn]
    simp only [adjugate,norm]
    ring
  · simp only [mul_b, one_b, adjugate]
    ring
  · simp only [mul_c, one_c, adjugate]
    ring

private theorem upper_reduced_window (t : ℝ) (ht : t^3+3*t=18) (ht0 : 2 ≤ t)
    (ht1 : t ≤ 9/4) (z : Cubic) (hn : norm z = 1)
    (lo : 1 ≤ value t z) (hi : value t z ≤ 150) : z = 1 := by
  obtain ⟨A,B,C⟩ := z
  let a : ℝ := A
  let b : ℝ := B
  let c : ℝ := C
  let R := a+b*t+c*t^2
  let X := (2*a-b*t-c*(t^2+6))/2
  let T := b-c*t
  change 1 ≤ R at lo
  change R ≤ 150 at hi
  have hn' : a^3-6*a^2*c+3*a*b^2-54*a*b*c+9*a*c^2+
      18*b^3+54*b*c^2+324*c^3=1 := by
    dsimp [a,b,c]
    have hh := hn
    dsimp only [norm] at hh
    exact_mod_cast hh
  have hid : R*(4*X^2+(3*t^2+12)*T^2)=4 := by
    dsimp [R,X,T]
    rw [show 4*((2*a-b*t-c*(t^2+6))/2)^2=(2*a-b*t-c*(t^2+6))^2 by ring,
      arch_identity a b c t ht, hn'] <;> norm_num
  have ht2 : 5 ≤ t^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr ht1) (show 0 ≤ t^2+3 by positivity)]
  have ht2' : t^2 ≤ (9/4:ℝ)^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr ht1) (show 0 ≤ 9/4+t by linarith)]
  have hQ : 0 ≤ 4*X^2+(3*t^2+12)*T^2 := by positivity
  have hQ' : 4*X^2+(3*t^2+12)*T^2 ≤ 4 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr lo) hQ]
  have hXT : 4*X^2+27*T^2 ≤ 4 := by
    nlinarith [mul_nonneg (show 0 ≤ 3*t^2-15 by linarith) (sq_nonneg T)]
  have hX : |X| ≤ 1 := by
    by_contra! bad
    have pos := mul_pos (sub_pos.mpr bad) (show 0 < |X|+1 by positivity)
    nlinarith [sq_abs X, sq_nonneg T]
  have hT : |T| ≤ 2/5 := by
    by_contra! bad
    have pos := mul_pos (sub_pos.mpr bad) (show 0 < |T|+2/5 by positivity)
    nlinarith [sq_abs T, sq_nonneg X]
  obtain ⟨hXm,hXp⟩ := abs_le.mp hX
  obtain ⟨hTm,hTp⟩ := abs_le.mp hT
  have htp : |t*T| ≤ 9/10 := by
    rw [abs_mul, abs_of_nonneg (show 0 ≤ t by linarith)]
    calc
      t*|T| ≤ (9/4:ℝ)*(2/5) := mul_le_mul ht1 hT (abs_nonneg T) (by norm_num)
      _ = _ := by norm_num
  obtain ⟨htm,htp'⟩ := abs_le.mp htp
  have hCeq : (6*c)*(t^2+1)=2*R-2*X-3*(t*T) := by dsimp [R,X,T]; ring
  have hcneg : -1 < c := by
    by_contra! bad
    nlinarith [mul_nonneg (show 0 ≤ -1-c by linarith) (show 0 ≤ t^2+1 by positivity)]
  have hcup : c < 9 := by
    by_contra! bad
    nlinarith [mul_nonneg (show 0 ≤ c-9 by linarith) (show 0 ≤ t^2+1 by positivity)]
  dsimp only [c] at hcneg hcup
  have hci0 : (-1:ℤ) < C := by exact_mod_cast hcneg
  have hci1 : C < (9:ℤ) := by exact_mod_cast hcup
  have ci0 : 0 ≤ C := by omega
  have ci8 : C ≤ 8 := by omega
  have cr0 : 0 ≤ c := by
    change (0:ℝ) ≤ (C:ℝ)
    exact_mod_cast ci0
  have cr8 : c ≤ 8 := by
    change (C:ℝ) ≤ 8
    exact_mod_cast ci8
  have hkt : c*(t-2) ≤ 2 := by
    calc
      _ ≤ 8*(1/4:ℝ) := mul_le_mul cr8 (by linarith) (by linarith) (by norm_num)
      _ = _ := by norm_num
  have hkt0 : 0 ≤ c*(t-2) := mul_nonneg cr0 (sub_nonneg.mpr ht0)
  have hkeq : b-2*c=T+c*(t-2) := by dsimp [T]; ring
  have klow : -1 < b-2*c := by linarith
  have khigh : b-2*c < 3 := by linarith
  dsimp only [b,c] at klow khigh
  have ki0 : (-1:ℤ) < B-2*C := by exact_mod_cast klow
  have ki2 : B-2*C < (3:ℤ) := by exact_mod_cast khigh
  have hlt : c*(t^2-5) ≤ 1/2 := by
    calc
      _ ≤ 8*(1/16:ℝ) := mul_le_mul cr8 (by linarith) (sub_nonneg.mpr ht2) (by norm_num)
      _ = _ := by norm_num
  have hlt0 : 0 ≤ c*(t^2-5) := mul_nonneg cr0 (sub_nonneg.mpr ht2)
  have hleq : 2*(a-8*c)=2*X+2*(c*(t^2-5))+t*T := by dsimp [X,T]; ring
  have llow : -2 < a-8*c := by linarith
  have lhigh : a-8*c < 2 := by linarith
  dsimp only [a,c] at llow lhigh
  have li0 : (-2:ℤ) < A-8*C := by exact_mod_cast llow
  have li1 : A-8*C < (2:ℤ) := by exact_mod_cast lhigh
  exact upper_box hn ci0 ci8 (by omega) (by omega) (by omega) (by omega)

private theorem reduced_window (t : ℝ) (ht : t^3+3*t=18) (ht0 : 2 ≤ t)
    (ht1 : t ≤ 9/4) (z : Cubic) (hn : norm z = 1)
    (lo : 1/150 ≤ value t z) (hi : value t z ≤ 150) : z = 1 := by
  by_cases large : 1 ≤ value t z
  · exact upper_reduced_window t ht ht0 ht1 z hn large hi
  have hinv := mul_adjugate hn
  have hnorm : norm (adjugate z) = 1 := by
    have h := congrArg norm hinv
    simpa only [norm_mul, hn, one_mul, norm_one] using h
  have hr : value t z * value t (adjugate z) = 1 := by
    rw [← value_mul t ht, hinv, value_one]
  have hz : 0 < value t z := by linarith
  have hadj0 : 0 < value t (adjugate z) := by
    by_contra! bad
    have := mul_nonpos_of_nonneg_of_nonpos hz.le bad
    linarith
  have low' : 1 ≤ value t (adjugate z) := by
    nlinarith [mul_nonneg (show 0 ≤ 1-value t z by linarith) hadj0.le]
  have high' : value t (adjugate z) ≤ 150 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr lo) hadj0.le]
  have ha := upper_reduced_window t ht ht0 ht1 (adjugate z) hnorm low' high'
  simpa only [ha,mul_one] using hinv

private theorem norm_pos_under_embedding (t : ℝ) (ht : t^3+3*t=18)
    (z : Cubic) (hz : norm z = 1) : 0 < value t z := by
  obtain ⟨a,b,c⟩ := z
  have hnorm := hz
  dsimp only [norm] at hnorm
  have hr : (a:ℝ)^3-6*(a:ℝ)^2*c+3*(a:ℝ)*b^2-54*(a:ℝ)*b*c+
      9*(a:ℝ)*c^2+18*(b:ℝ)^3+54*(b:ℝ)*c^2+324*(c:ℝ)^3=1 := by
    exact_mod_cast hnorm
  have hh := arch_identity (a:ℝ) (b:ℝ) (c:ℝ) t ht
  rw [hr] at hh
  have hprod : 0 < ((a:ℝ)+b*t+c*t^2) *
      ((2*(a:ℝ)-b*t-c*(t^2+6))^2+(3*t^2+12)*((b:ℝ)-c*t)^2) := by linarith
  exact pos_of_mul_pos_left hprod (by positivity)

private theorem undo (u v z : Cubic) (n : ℕ) (huv : u*v=1)
    (h : z*u^n=1) : z=v^n := by
  calc
    z = z*(u*v)^n := by rw [huv, one_pow, mul_one]
    _ = (z*u^n)*v^n := by rw [mul_pow, mul_assoc]
    _ = v^n := by rw [h, one_mul]

/-- Every norm-one element is a nonnegative power of one of the two reciprocal units. -/
theorem norm_one_unit_powers (z : Cubic) (hz : norm z = 1) :
    ∃ n : ℕ, z = unitSmall^n ∨ z = unitLarge^n := by
  obtain ⟨t, ⟨ht0,ht1⟩, ht⟩ :=
    intermediate_value_Icc (f:=fun x : ℝ => x^3+3*x)
      (show (2:ℝ) ≤ 9/4 by norm_num) (by fun_prop)
      (show (18:ℝ) ∈ Set.Icc ((2:ℝ)^3+3*2) ((9/4:ℝ)^3+3*(9/4)) by
        constructor <;> norm_num)
  change t^3+3*t=18 at ht
  let r := value t z
  let u := value t unitSmall
  let v := value t unitLarge
  have hr : 0<r := norm_pos_under_embedding t ht z hz
  have hu : 0<u := norm_pos_under_embedding t ht unitSmall unitSmall_norm
  have huv : u*v=1 := by
    change value t unitSmall * value t unitLarge = 1
    rw [← value_mul t ht, units_inverse, value_one]
  have hvt : v=9577+2675*t+1193*t^2 := by norm_num [v,value,unitLarge]
  have hv : 1<v := by rw [hvt]; nlinarith [sq_nonneg t]
  have hvmax : v≤22500 := by
    rw [hvt]
    nlinarith [mul_nonneg (sub_nonneg.mpr ht1) (show 0 ≤ 9/4+t by linarith)]
  have hu1 : u<1 := by nlinarith [mul_pos hu (sub_pos.mpr hv)]
  have hp (n:ℕ) : u^n*v^n=1 := by rw [← mul_pow, huv, one_pow]
  by_cases h : 1 ≤ 150*r
  · obtain ⟨n,hn,hn'⟩ := exists_nat_pow_near h hv
    have hn0 : 0 ≤ u^n := (pow_pos hu _).le
    have h1 := mul_le_mul_of_nonneg_right hn hn0
    have h2 := mul_le_mul_of_nonneg_right hn'.le hn0
    rw [pow_succ] at h2
    have hlo : 1/150 ≤ r*u^n := by nlinarith [hp n]
    have hhi : r*u^n ≤ 150 := by nlinarith [congrArg (fun x:ℝ => x*v) (hp n)]
    have hw := reduced_window t ht ht0 ht1 (z*unitSmall^n)
      (by rw [norm_mul,hz,norm_pow_eq_one unitSmall_norm,one_mul])
    have he : value t (z*unitSmall^n)=r*u^n := by rw [value_mul t ht,value_pow t ht]
    exact ⟨n, Or.inr (undo unitSmall unitLarge z n units_inverse
      (hw (by rw [he]; exact hlo) (by rw [he]; exact hhi)))⟩
  · obtain ⟨n,hn,hn'⟩ := exists_nat_pow_near_of_lt_one
      (show 0 < 150*r by positivity) (le_of_not_ge h) hu hu1
    let m:=n+1
    have h1 := mul_le_mul_of_nonneg_right hn.le (pow_pos (lt_trans zero_lt_one hv) m).le
    have h2 := mul_le_mul_of_nonneg_right hn' (pow_pos (lt_trans zero_lt_one hv) m).le
    have h0 : u^(n+1)*v^m=1 := hp m
    have h3 : u^n*v^m=v := by
      dsimp [m]
      rw [pow_succ v, ← mul_assoc, hp n, one_mul]
    have hlo : 1/150 ≤ r*v^m := by nlinarith [h0]
    have hhi : r*v^m ≤ 150 := by nlinarith [h3]
    have hw := reduced_window t ht ht0 ht1 (z*unitLarge^m)
      (by rw [norm_mul,hz,norm_pow_eq_one unitLarge_norm,one_mul])
    have he : value t (z*unitLarge^m)=r*v^m := by rw [value_mul t ht,value_pow t ht]
    exact ⟨m, Or.inl (undo unitLarge unitSmall z m ((mul_comm _ _).trans units_inverse)
      (hw (by rw [he]; exact hlo) (by rw [he]; exact hhi)))⟩


end Mordell82.Cubic

namespace Mordell82.Cubic


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def addTr (x y : Cubic) : Cubic :=
  ⟨x.a + y.a, x.b + y.b, x.c + y.c⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def scaleTr (m : ℤ) (x : Cubic) : Cubic :=
  ⟨m*x.a, m*x.b, m*x.c⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def perturb (q : ℤ) (x : Cubic) : Cubic :=
  ⟨1+q*x.a, q*x.b, q*x.c⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def triangular : ℕ → ℤ
  | 0 => 0
  | n+1 => triangular n + n

/- Integral Taylor expansion about the identity through the quadratic term. -/
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem expansion (q : ℤ) (x : Cubic) (n : ℕ) :
    ∃ w : Cubic, (perturb q x)^n =
      perturb q (addTr (scaleTr n x)
        (addTr (scaleTr (q*triangular n) (x*x)) (scaleTr (q^2) w))) := by
  induction n with
  | zero =>
    refine ⟨⟨0,0,0⟩, ?_⟩
    apply Cubic.coord_ext <;> simp [perturb, addTr, scaleTr, triangular]
  | succ n ih =>
    obtain ⟨w, hw⟩ := ih
    refine ⟨addTr w (addTr (scaleTr (triangular n) ((x*x)*x)) (scaleTr q (w*x))), ?_⟩
    rw [pow_succ, hw]
    apply Cubic.coord_ext <;>
      simp only [perturb, addTr, scaleTr, triangular, Nat.cast_succ, mul_a, mul_b, mul_c] <;> ring

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem lift_twenty_nine (s : ℤ) (x : Cubic) (hx : ¬ (29 : ℤ) ∣ x.c) :
    ∃ y : Cubic, (perturb (29*s) x)^29 = perturb (29*(29*s)) y ∧ ¬ (29 : ℤ) ∣ y.c := by
  obtain ⟨w, hw⟩ := expansion (29*s) x 29
  let z := addTr (scaleTr (14*s) (x*x)) (scaleTr (s^2) w)
  refine ⟨addTr x (scaleTr 29 z), ?_, ?_⟩
  · rw [hw]
    have val : triangular 29 = 406 := by decide
    apply Cubic.coord_ext <;>
      simp only [val, perturb, addTr, scaleTr, z, Nat.cast_ofNat] <;> ring
  · rintro ⟨j, hj⟩
    apply hx
    refine ⟨j-z.c, ?_⟩
    change x.c + 29*z.c = 29*j at hj
    linarith

/- A nonzero first digit in the t² coordinate survives all positive powers,
after removing the exact power of 29 in the exponent. -/
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem positive_power (n : ℕ) :
    ∀ (s : ℤ), s ≠ 0 → ∀ x : Cubic, (¬ (29 : ℤ) ∣ x.c) →
      ((perturb (29*s) x)^n).c = 0 → n = 0 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro s hs x hx hz
    by_cases hzero : n = 0
    · exact hzero
    by_cases hd : 29 ∣ n
    · obtain ⟨t, ht⟩ := hd
      have hlt : t < n := by omega
      obtain ⟨y, hp, hy⟩ := lift_twenty_nine s x hx
      have hyt : ((perturb (29*(29*s)) y)^t).c = 0 := by
        rw [← hp, ← pow_mul, ← ht]
        exact hz
      have et := ih t hlt (29*s) (mul_ne_zero (by decide) hs) y hy hyt
      omega
    · obtain ⟨w, hw⟩ := expansion (29*s) x n
      rw [hw] at hz
      change (29*s)*((n : ℤ)*x.c + ((29*s*triangular n)*(x*x).c + (29*s)^2*w.c)) = 0 at hz
      have he := (mul_eq_zero.mp hz).resolve_left (mul_ne_zero (by decide) hs)
      have hm : (29 : ℤ) ∣ (n : ℤ)*x.c := by
        refine ⟨-(s*triangular n*(x*x).c + 29*s^2*w.c), ?_⟩
        linear_combination he
      have prime : Prime (29 : ℤ) := by norm_num
      have nn : (29 : ℤ) ∣ (n : ℤ) := (prime.dvd_mul.mp hm).resolve_right hx
      exact False.elim (hd (by exact_mod_cast nn))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem nonzero_coordinate (g x : Cubic)
    (hg : g^24 = perturb 29 x) (hx : ¬ (29 : ℤ) ∣ x.c)
    (period : ∀ i : Fin 24, (29 : ℤ) ∣ (g^i.val).c → i.val = 0)
    (n : ℕ) (hn : (g^n).c = 0) : n = 0 := by
  have split : g^n = g^(n%24) * (perturb 29 x)^(n/24) := by
    rw [← hg, ← pow_mul, ← pow_add, Nat.mod_add_div]
  obtain ⟨w, hw⟩ := expansion 29 x (n/24)
  let y := addTr (scaleTr ((n/24 : ℕ) : ℤ) x)
    (addTr (scaleTr (29*triangular (n/24)) (x*x)) (scaleTr (29^2) w))
  have hpow : (perturb 29 x)^(n/24) = perturb 29 y := hw
  let z := g^(n%24)
  have h : (z * perturb 29 y).c = 0 := by
    change (g^(n%24) * perturb 29 y).c = 0
    rwa [← hpow, ← split]
  have hm : (29 : ℤ) ∣ z.c := by
    refine ⟨-(z.a*y.c + z.b*y.b + z.c*y.a - 3*z.c*y.c), ?_⟩
    change z.a*(29*y.c) + z.b*(29*y.b) + z.c*(1+29*y.a) - 3*z.c*(29*y.c) = 0 at h
    linear_combination h
  have hr := period ⟨n%24,Nat.mod_lt _ (by decide)⟩ hm
  change n%24 = 0 at hr
  rw [split, hr, pow_zero, one_mul] at hn
  have hm0 := positive_power (n/24) 1 (by decide) x hx (by simpa using hn)
  omega

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def firstDigit (g : Cubic) : Cubic :=
  ⟨((g^24).a - 1)/29, (g^24).b/29, (g^24).c/29⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem unitSmall_zero_quadratic_exponent (n : ℕ) (h : (unitSmall^n).c = 0) : n = 0 :=
  nonzero_coordinate unitSmall (firstDigit unitSmall) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) n h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem unitLarge_zero_quadratic_exponent (n : ℕ) (h : (unitLarge^n).c = 0) : n = 0 :=
  nonzero_coordinate unitLarge (firstDigit unitLarge) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) n h

end Mordell82.Cubic

namespace Mordell82

theorem thue_unique (u v : ℤ) (h : u ^ 3 + 3 * u * v ^ 2 - 18 * v ^ 3 = 1) :
    u = 1 ∧ v = 0 :=
  Cubic.thue_unique_of_unit_certificates Cubic.norm_one_unit_powers
    Cubic.unitSmall_zero_quadratic_exponent Cubic.unitLarge_zero_quadratic_exponent u v h

end Mordell82

namespace Mordell82

/-- The real and irrational coefficients of (h + k√82)(b + √82)³. -/
def boxRe (b h k : ℤ) : ℤ :=
  h * (b ^ 3 + 246 * b) + 82 * k * (3 * b ^ 2 + 82)

def boxIm (b h k : ℤ) : ℤ :=
  h * (3 * b ^ 2 + 82) + k * (b ^ 3 + 246 * b)

private theorem box_shape : ∀ ai : Fin 19, ∀ bi : Fin 9,
    let a : ℤ := (ai.val : ℤ) - 9
    let b : ℤ := (bi.val : ℤ) - 4
    a ≠ 0 → 2 * |b| ≤ |a| → a ∣ b ^ 2 - 82 →
    (a = 1 ∨ a = -1) ∨ |a| = 2 ∨ |a| = 3 ∨ |a| = 6 ∨
      (|a| = 9 ∧ (b = 1 ∨ b = -1)) := by
  decide +kernel

private theorem no_square_mod (m : ℕ) [NeZero m] (n h : ℤ)
    (obs : ∀ u : ZMod m, u ^ 2 ≠ (n : ZMod m)) (e : h ^ 2 = n) : False := by
  apply obs (h : ZMod m)
  simpa only [Int.cast_pow] using congrArg (fun z : ℤ => (z : ZMod m)) e

private theorem no_three (h k : ℤ)
    (e : h ^ 2 = 82 * k ^ 2 + 27 ∨ h ^ 2 = 82 * k ^ 2 - 27) : False := by
  have obs : ∀ u v : ZMod 8, u ^ 2 ≠ 82 * v ^ 2 + 27 ∧ u ^ 2 ≠ 82 * v ^ 2 - 27 := by
    decide +kernel
  rcases e with e | e
  · apply (obs (h : ZMod 8) (k : ZMod 8)).1
    simpa only [Int.cast_pow, Int.cast_add, Int.cast_mul, Int.cast_ofNat] using
      congrArg (fun z : ℤ => (z : ZMod 8)) e
  · apply (obs (h : ZMod 8) (k : ZMod 8)).2
    simpa only [Int.cast_pow, Int.cast_sub, Int.cast_mul, Int.cast_ofNat] using
      congrArg (fun z : ℤ => (z : ZMod 8)) e

private theorem no_six (h k : ℤ)
    (e : h ^ 2 = 82 * k ^ 2 + 216 ∨ h ^ 2 = 82 * k ^ 2 - 216) : False := by
  have obs : ∀ u : ZMod 41, u ^ 2 ≠ 216 ∧ u ^ 2 ≠ -216 := by decide +kernel
  have hz : (82 : ZMod 41) = 0 := by decide +kernel
  rcases e with e | e
  · apply (obs (h : ZMod 41)).1
    simpa only [Int.cast_pow, Int.cast_add, Int.cast_mul, Int.cast_ofNat, hz, zero_mul, zero_add]
      using congrArg (fun z : ℤ => (z : ZMod 41)) e
  · apply (obs (h : ZMod 41)).2
    simpa only [Int.cast_pow, Int.cast_sub, Int.cast_mul, Int.cast_ofNat, hz, zero_mul, zero_sub]
      using congrArg (fun z : ℤ => (z : ZMod 41)) e

private theorem no_two (h K : ℤ) (hK₀ : 0 ≤ K) (hK₆ : K ≤ 6)
    (e : h ^ 2 = 82 * K ^ 2 + 8 ∨ h ^ 2 = 82 * K ^ 2 - 8) : False := by
  interval_cases K <;> rcases e with e | e
  · exact no_square_mod 3 (8) h (by decide +kernel) e
  · exact no_square_mod 5 (-8) h (by decide +kernel) (by norm_num at e; exact e)
  · exact no_square_mod 4 (90) h (by decide +kernel) e
  · exact no_square_mod 3 (74) h (by decide +kernel) e
  · exact no_square_mod 9 (336) h (by decide +kernel) e
  · exact no_square_mod 3 (320) h (by decide +kernel) e
  · exact no_square_mod 3 (746) h (by decide +kernel) e
  · exact no_square_mod 4 (730) h (by decide +kernel) e
  · exact no_square_mod 9 (1320) h (by decide +kernel) e
  · exact no_square_mod 3 (1304) h (by decide +kernel) e
  · exact no_square_mod 4 (2058) h (by decide +kernel) e
  · exact no_square_mod 3 (2042) h (by decide +kernel) e
  · exact no_square_mod 3 (2960) h (by decide +kernel) e
  · exact no_square_mod 11 (2944) h (by decide +kernel) e

private theorem nine_norm (h K : ℤ) (hK₀ : 0 ≤ K) (hK₆ : K ≤ 6)
    (e : h ^ 2 = 82 * K ^ 2 + 729 ∨ h ^ 2 = 82 * K ^ 2 - 729) :
    (K = 0 ∧ h ^ 2 = 729) ∨ (K = 3 ∧ h ^ 2 = 9) := by
  interval_cases K <;> rcases e with e | e
  · exact Or.inl ⟨rfl, e⟩
  · exfalso; exact no_square_mod 4 (-729) h (by decide +kernel) (by norm_num at e; exact e)
  · exfalso; exact no_square_mod 4 (811) h (by decide +kernel) e
  · exfalso; exact no_square_mod 5 (-647) h (by decide +kernel) (by norm_num at e; exact e)
  · exfalso; exact no_square_mod 5 (1057) h (by decide +kernel) e
  · exfalso; exact no_square_mod 4 (-401) h (by decide +kernel) (by norm_num at e; exact e)
  · exfalso; exact no_square_mod 4 (1467) h (by decide +kernel) e
  · exact Or.inr ⟨rfl, e⟩
  · exfalso; exact no_square_mod 11 (2041) h (by decide +kernel) e
  · exfalso; exact no_square_mod 4 (583) h (by decide +kernel) e
  · exfalso; exact no_square_mod 4 (2779) h (by decide +kernel) e
  · exfalso; exact no_square_mod 7 (1321) h (by decide +kernel) e
  · exfalso; exact no_square_mod 7 (3681) h (by decide +kernel) e
  · exfalso; exact no_square_mod 4 (2223) h (by decide +kernel) e

private theorem signs {z t : ℤ} (e : |z| = t) : z = t ∨ z = -t := by
  rcases le_or_gt 0 z with hz | hz
  · exact Or.inl ((abs_of_nonneg hz).symm.trans e)
  · rw [abs_of_neg hz] at e
    exact Or.inr (by omega)

private theorem square_signs {z t : ℤ} (e : z ^ 2 = t ^ 2) : z = t ∨ z = -t := by
  have hz : (z - t) * (z + t) = 0 := by nlinarith only [e]
  rcases mul_eq_zero.mp hz with eqn | eqn <;> omega

private theorem nine_divisor (a b h k : ℤ) (ha : a = 9 ∨ a = -9) (hb : b = 1 ∨ b = -1)
    (hs : (k = 0 ∧ (h = 27 ∨ h = -27)) ∨
          ((k = 3 ∨ k = -3) ∧ (h = 3 ∨ h = -3)))
    (hi : a ^ 3 ∣ boxIm b h k) : False := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
    rcases hs with ⟨rfl, rfl | rfl⟩ | ⟨rfl | rfl, rfl | rfl⟩ <;>
    revert hi <;> decide +kernel

theorem reduced_form_box (a b h k : ℤ)
    (ha : a ≠ 0) (ha9 : |a| ≤ 9) (hb : 2 * |b| ≤ |a|)
    (hd : a ∣ b ^ 2 - 82) (hk : |k| ≤ 6) (hh : |h| ≤ 61)
    (hn : |h ^ 2 - 82 * k ^ 2| = |a ^ 3|)
    (hr : a ^ 3 ∣ boxRe b h k) (hi : a ^ 3 ∣ boxIm b h k) :
    a = 1 ∨ a = -1 := by
  clear hh hr
  have ba := abs_le.mp ha9
  have bb : |b| ≤ 4 := by omega
  have bb' := abs_le.mp bb
  let ai : Fin 19 := ⟨(a + 9).toNat, by omega⟩
  let bi : Fin 9 := ⟨(b + 4).toNat, by omega⟩
  have ea : (ai.val : ℤ) - 9 = a := by dsimp [ai]; omega
  have eb : (bi.val : ℤ) - 4 = b := by dsimp [bi]; omega
  have shape := box_shape ai bi
  try dsimp only at shape
  rw [ea, eb] at shape
  have hN : h ^ 2 = 82 * |k| ^ 2 + |a| ^ 3 ∨ h ^ 2 = 82 * |k| ^ 2 - |a| ^ 3 := by
    simp only [sq_abs]
    rw [abs_pow] at hn
    rcases signs hn with e | e
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  rcases shape ha hb hd with yes | h₂ | h₃ | h₆ | ⟨h₉, hb₉⟩
  · exact yes
  · exfalso
    apply no_two h |k| (abs_nonneg _) hk
    simpa only [h₂, show (2 : ℤ) ^ 3 = 8 by decide] using hN
  · exfalso
    apply no_three h |k|
    simpa only [h₃, show (3 : ℤ) ^ 3 = 27 by decide] using hN
  · exfalso
    apply no_six h |k|
    simpa only [h₆, show (6 : ℤ) ^ 3 = 216 by decide] using hN
  · exfalso
    have e := nine_norm h |k| (abs_nonneg _) hk (by
      simpa only [h₉, show (9 : ℤ) ^ 3 = 729 by decide] using hN)
    apply nine_divisor a b h k (signs h₉) hb₉ _ hi
    rcases e with ⟨eK, eH⟩ | ⟨eK, eH⟩
    · exact Or.inl ⟨by rcases signs eK with v | v <;> omega,
        square_signs (t := 27) eH⟩
    · exact Or.inr ⟨signs eK,
        square_signs (t := 3) eH⟩

end Mordell82

/-! Reduction of a binary integral quadratic form of quarter-discriminant 82.
The chosen integral basis has determinant +1, including after the comparison
with the swapped basis. -/
namespace Mordell82.Gauss

def value (a b c u v : ℤ) : ℤ := a * u ^ 2 + 2 * b * u * v + c * v ^ 2

def mixed (a b c u v s t : ℤ) : ℤ :=
  a * u * s + b * (u * t + v * s) + c * v * t

theorem discriminant_change (a b c u v s t : ℤ) :
    (mixed a b c u v s t) ^ 2 - value a b c u v * value a b c s t =
      (b ^ 2 - a * c) * (u * t - v * s) ^ 2 := by
  unfold mixed value
  ring

private theorem no_square (b : ℤ) : b ^ 2 ≠ 82 := by
  intro h
  by_cases lo : b ≤ -10
  · nlinarith [sq_nonneg (b + 10)]
  by_cases hi : 10 ≤ b
  · nlinarith [sq_nonneg (b - 10)]
  have pos : 0 ≤ (9 - b) * (9 + b) := mul_nonneg (by omega) (by omega)
  nlinarith

private theorem centered_pos (a b : ℤ) (ha : 0 < a) :
    ∃ q : ℤ, 2 * |b - q*a| ≤ a := by
  have lo := Int.emod_nonneg b (ne_of_gt ha)
  have hi := Int.emod_lt_of_pos b ha
  have div := Int.emod_add_mul_ediv b a
  by_cases h : 2 * (b % a) ≤ a
  · refine ⟨b / a, ?_⟩
    have same : b - b/a*a = b%a := by nlinarith [div]
    rw [same, abs_of_nonneg lo]
    exact h
  · refine ⟨b/a + 1, ?_⟩
    have same : b - (b/a + 1)*a = b%a-a := by nlinarith [div]
    rw [same, abs_of_nonpos (by omega : b%a-a ≤ 0)]
    omega

private theorem centered (a b : ℤ) (ha : a ≠ 0) :
    ∃ q : ℤ, 2 * |b - q*a| ≤ |a| := by
  by_cases pos : 0 < a
  · simpa [abs_of_pos pos] using centered_pos a b pos
  · obtain ⟨q, hq⟩ := centered_pos (-a) b (by omega)
    refine ⟨-q, ?_⟩
    simpa only [neg_mul, mul_neg, abs_of_neg (by omega : a < 0)] using hq

private theorem small_leading {A B C : ℤ} (disc : B ^ 2 - A * C = 82)
    (center : 2 * |B| ≤ |A|) (minimal : |A| ≤ |C|) : |A| ≤ 9 := by
  have hprod : |A| ^ 2 ≤ |A * C| := by
    rw [abs_mul, pow_two]
    exact mul_le_mul_of_nonneg_left minimal (abs_nonneg A)
  have eq : A * C = B ^ 2 - 82 := by linarith
  rw [eq] at hprod
  by_cases high : 0 ≤ B ^ 2 - 82
  · rw [abs_of_nonneg high] at hprod
    have bnd : |B| ≤ |A| := by linarith [abs_nonneg B]
    have sq : |B| ^ 2 ≤ |A| ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg B) bnd 2
    simp only [sq_abs] at sq hprod
    linarith
  · rw [abs_of_neg (lt_of_not_ge high)] at hprod
    by_contra! large
    have ten : 10 ≤ |A| := by omega
    nlinarith [sq_nonneg (|A| - 10), sq_nonneg B]

/-- The two coefficient columns are an oriented integral basis. The displayed
absolute values lie in the integers. -/
theorem reduced_basis (a b c : ℤ) (disc : b ^ 2 - a*c = 82) :
    ∃ u v s t : ℤ, u*t-v*s = 1 ∧
      0 < |value a b c u v| ∧ |value a b c u v| ≤ 9 ∧
      2 * |mixed a b c u v s t| ≤ |value a b c u v| ∧
      (mixed a b c u v s t)^2 - value a b c u v * value a b c s t = 82 := by
  classical
  let P (n : ℕ) : Prop := ∃ u v s t : ℤ, u*t-v*s = 1 ∧
    (value a b c u v).natAbs = n
  have nonempty : ∃ n, P n :=
    ⟨(value a b c 1 0).natAbs, 1, 0, 0, 1, by decide, rfl⟩
  obtain ⟨u,v,s,t,det,minimum⟩ := Nat.find_spec nonempty
  have least (i j k l : ℤ) (h : i*l-j*k = 1) :
      |value a b c u v| ≤ |value a b c i j| := by
    have hn := Nat.find_min' nonempty
      (show P (value a b c i j).natAbs from ⟨i,j,k,l,h,rfl⟩)
    rw [← minimum] at hn
    simpa only [Int.natCast_natAbs] using
      (show ((value a b c u v).natAbs : ℤ) ≤ ((value a b c i j).natAbs : ℤ) by
        exact_mod_cast hn)
  have hd (i j k l : ℤ) (h : i*l-j*k = 1) :
      (mixed a b c i j k l)^2 - value a b c i j * value a b c k l = 82 := by
    rw [discriminant_change, disc, h] <;> norm_num
  have nz : value a b c u v ≠ 0 := by
    intro bad
    have h := hd u v s t det
    rw [bad, zero_mul, sub_zero] at h
    exact no_square _ h
  obtain ⟨q,hq⟩ := centered (value a b c u v) (mixed a b c u v s t) nz
  let S := s - q*u
  let T := t - q*v
  have orientation : u*T-v*S=1 := by
    dsimp [S,T]
    linear_combination det
  have mixed_shear : mixed a b c u v S T =
      mixed a b c u v s t - q*value a b c u v := by
    dsimp [S,T,mixed,value]
    ring
  have hc : 2*|mixed a b c u v S T| ≤ |value a b c u v| := by
    rw [mixed_shear]
    exact hq
  have flip : S*(-v)-T*(-u)=1 := by linear_combination orientation
  have hmin := least S T (-u) (-v) flip
  exact ⟨u,v,S,T,orientation,abs_pos.mpr nz,
    small_leading (hd u v S T orientation) hc hmin,hc,hd u v S T orientation⟩

theorem mordell_reduced_basis (x y : ℤ) (eqn : x^2 - y^3 = 82) :
    ∃ u v s t : ℤ, u*t-v*s = 1 ∧
      0 < |value y x (y^2) u v| ∧ |value y x (y^2) u v| ≤ 9 ∧
      2 * |mixed y x (y^2) u v s t| ≤ |value y x (y^2) u v| ∧
      (mixed y x (y^2) u v s t)^2 -
        value y x (y^2) u v * value y x (y^2) s t = 82 := by
  apply reduced_basis
  linear_combination eqn

end Mordell82.Gauss

namespace Mordell82

namespace QuadraticBridge

abbrev R := Zsqrtd (82 : ℤ)

def alpha (x : ℤ) : R := ⟨x, 1⟩

def vec (x y u v : ℤ) : R := ⟨y*u + x*v, v⟩

/-- The integral coefficients of (yu+(x+√82)v)³/(x+√82). -/
def quotientCube (x y u v : ℤ) : R :=
  ⟨x*u^3 + 3*y^2*u^2*v + 3*x*y*u*v^2 + (x^2+82)*v^3,
   -u^3 + 3*y*u*v^2 + 2*x*v^3⟩

theorem cube_identity (x y u v : ℤ) (eqn : x^2-y^3=82) :
    vec x y u v ^ 3 = alpha x * quotientCube x y u v := by
  apply Zsqrtd.ext
  · simp [vec, alpha, quotientCube, pow_succ] <;> linear_combination -(u^3)*eqn
  · simp [vec, alpha, quotientCube, pow_succ] <;> ring

theorem vector_norm (x y u v : ℤ) (eqn : x^2-y^3=82) :
    (vec x y u v).norm = y * Gauss.value y x (y^2) u v := by
  dsimp [vec, Zsqrtd.norm, Gauss.value]
  linear_combination v^2 * eqn

theorem alpha_norm (x y : ℤ) (eqn : x^2-y^3=82) : (alpha x).norm = y^3 := by
  dsimp [alpha, Zsqrtd.norm]
  linear_combination eqn

theorem quotient_norm (x y u v : ℤ) (hy : y ≠ 0) (eqn : x^2-y^3=82) :
    (quotientCube x y u v).norm = (Gauss.value y x (y^2) u v)^3 := by
  have hn := congrArg Zsqrtd.norm (cube_identity x y u v eqn)
  change (vec x y u v ^ 3).norm = (alpha x * quotientCube x y u v).norm at hn
  have cubeNorm (w : R) : (w^3).norm = w.norm^3 := by
    simpa only [pow_succ, pow_zero, one_mul, Zsqrtd.norm_mul]
  rw [cubeNorm, Zsqrtd.norm_mul, vector_norm x y u v eqn, alpha_norm x y eqn, mul_pow] at hn
  exact mul_left_cancel₀ (pow_ne_zero 3 hy) hn.symm

theorem scalar_cancel (n : ℤ) (hn : n ≠ 0) {w z : R} (he : (n : R)*w = (n : R)*z) :
    w = z := by
  apply Zsqrtd.ext
  · have hr := congrArg Zsqrtd.re he
    simpa using (mul_left_cancel₀ hn (show n*w.re = n*z.re by simpa using hr))
  · have hi := congrArg Zsqrtd.im he
    simpa using (mul_left_cancel₀ hn (show n*w.im = n*z.im by simpa using hi))

theorem norm_cancel (a : R) (ha : a.norm ≠ 0) {w z : R} (he : a*w = a*z) : w = z := by
  apply scalar_cancel a.norm ha
  rw [Zsqrtd.norm_eq_mul_conj]
  calc
    a * star a * w = star a * (a*w) := by ring
    _ = star a * (a*z) := by rw [he]
    _ = a * star a * z := by ring

theorem mixed_product (x y u v s t : ℤ) (eqn : x^2-y^3=82) (det : u*t-v*s=1) :
    star (vec x y u v) * vec x y s t = (y : R) *
      (⟨Gauss.mixed y x (y^2) u v s t, 1⟩ : R) := by
  apply Zsqrtd.ext
  · simp [vec, Gauss.mixed] <;> linear_combination v*t*eqn
  · simp [vec] <;> linear_combination y*det

theorem change_vector (x y u v s t : ℤ) (hy : y ≠ 0) (eqn : x^2-y^3=82)
    (det : u*t-v*s=1) :
    vec x y u v * (⟨Gauss.mixed y x (y^2) u v s t, 1⟩ : R) =
      (Gauss.value y x (y^2) u v : R) * vec x y s t := by
  let w := vec x y u v
  let z := vec x y s t
  let B : R := ⟨Gauss.mixed y x (y^2) u v s t, 1⟩
  let A := Gauss.value y x (y^2) u v
  have hm : star w * z = (y : R)*B := mixed_product x y u v s t eqn det
  have hn : w.norm = y*A := vector_norm x y u v eqn
  have hnorm : w * star w = (y : R)*(A : R) := by
    rw [← Zsqrtd.norm_eq_mul_conj, hn, Int.cast_mul]
  apply scalar_cancel y hy
  change (y : R)*(w*B) = (y : R)*((A : R)*z)
  calc
    (y : R)*(w*B) = w*((y : R)*B) := by ring
    _ = w*(star w*z) := by rw [hm]
    _ = (w*star w)*z := by ring
    _ = (y : R)*((A : R)*z) := by rw [hnorm]; ring

theorem cubic_divisibility (x y u v s t : ℤ) (hy : y ≠ 0) (eqn : x^2-y^3=82)
    (det : u*t-v*s=1) :
    quotientCube x y u v * (⟨Gauss.mixed y x (y^2) u v s t, 1⟩ : R)^3 =
      ((Gauss.value y x (y^2) u v ^ 3 : ℤ) : R) * quotientCube x y s t := by
  let w := vec x y u v
  let z := vec x y s t
  let E := quotientCube x y u v
  let T := quotientCube x y s t
  let B : R := ⟨Gauss.mixed y x (y^2) u v s t, 1⟩
  let A := Gauss.value y x (y^2) u v
  have hw : w^3 = alpha x * E := cube_identity x y u v eqn
  have hz : z^3 = alpha x * T := cube_identity x y s t eqn
  have hc : w*B = (A : R)*z := change_vector x y u v s t hy eqn det
  apply norm_cancel (alpha x) (by rw [alpha_norm x y eqn]; exact pow_ne_zero 3 hy)
  change alpha x * (E*B^3) = alpha x * (((A^3 : ℤ) : R)*T)
  calc
    alpha x * (E*B^3) = (alpha x*E)*B^3 := by ring
    _ = (w*B)^3 := by rw [← hw, mul_pow]
    _ = ((A : R)*z)^3 := by rw [hc]
    _ = alpha x * (((A^3 : ℤ) : R)*T) := by rw [mul_pow, hz, Int.cast_pow]; ring

end QuadraticBridge
end Mordell82

namespace Mordell82

abbrev Quad82 := Zsqrtd (82 : ℤ)

def eps82 : Quad82 := ⟨9,1⟩
def eps82Inv : Quad82 := ⟨-9,1⟩

theorem eps82_mul_inv : eps82 * eps82Inv = 1 := by decide

private def InClasses (u v x : Quad82) : Prop :=
  ∃ z : Quad82, x = z^3 ∨ x = z^3*u ∨ x = z^3*v

private theorem swapClasses {u v x : Quad82} (h : InClasses u v x) : InClasses v u x := by
  obtain ⟨z, hz | hz | hz⟩ := h
  · exact ⟨z, Or.inl hz⟩
  · exact ⟨z, Or.inr (Or.inr hz)⟩
  · exact ⟨z, Or.inr (Or.inl hz)⟩

private theorem stepClasses {u v x : Quad82} (hu : u*v=1) (h : InClasses u v x) :
    InClasses u v (x*u) := by
  obtain ⟨z, hz | hz | hz⟩ := h
  · exact ⟨z, Or.inr (Or.inl (by rw [hz]))⟩
  · refine ⟨z*u, Or.inr (Or.inr ?_)⟩
    calc
      x*u = z^3*u^2 := by rw [hz]; ring
      _ = z^3*u^2*(u*v) := by rw [hu, mul_one]
      _ = (z*u)^3*v := by ring
  · refine ⟨z, Or.inl ?_⟩
    rw [hz, mul_assoc, mul_comm v u, hu, mul_one]

private theorem conjugate_step {u v x : Quad82} (hu : u*v=1) (h : InClasses u v x) :
    InClasses u v (x*v) :=
  swapClasses (stepClasses (by rw [mul_comm]; exact hu : v*u=1) (swapClasses h))

private theorem reduce_abs (a b : ℤ) (hb : b ≠ 0)
    (hn : -1 ≤ a*a-82*b*b ∧ a*a-82*b*b ≤ 1) :
    |a-9*b| < |b| ∨ |a+9*b| < |b| := by
  have bp : 1 ≤ |b| := by have := abs_pos.mpr hb; omega
  have bn : 1 ≤ |b| * |b| := by nlinarith [mul_self_le_mul_self (show (0:ℤ) ≤ 1 by decide) bp]
  have hab : -1 ≤ |a| ^2-82 * |b| ^2 ∧ |a| ^2-82 * |b| ^2 ≤ 1 := by
    simp only [sq_abs]
    simpa only [sq, mul_assoc] using hn
  have low : 8 * |b| < |a| := by
    by_contra! h
    have hs := mul_self_le_mul_self (abs_nonneg a) h
    nlinarith [hab.1]
  have high : |a| < 10 * |b| := by
    by_contra! h
    have hs := mul_self_le_mul_self (show 0 ≤ 10 * |b| by positivity) h
    nlinarith [hab.2]
  by_cases ha : 0 ≤ a
  · by_cases hb' : 0 ≤ b
    · rw [abs_of_nonneg ha, abs_of_nonneg hb'] at low high
      left
      rw [abs_of_nonneg hb']
      exact abs_lt.mpr ⟨by omega, by omega⟩
    · rw [abs_of_nonneg ha, abs_of_neg (lt_of_not_ge hb')] at low high
      right
      rw [abs_of_neg (lt_of_not_ge hb')]
      exact abs_lt.mpr ⟨by omega, by omega⟩
  · by_cases hb' : 0 ≤ b
    · rw [abs_of_neg (lt_of_not_ge ha), abs_of_nonneg hb'] at low high
      right
      rw [abs_of_nonneg hb']
      exact abs_lt.mpr ⟨by omega, by omega⟩
    · rw [abs_of_neg (lt_of_not_ge ha), abs_of_neg (lt_of_not_ge hb')] at low high
      left
      rw [abs_of_neg (lt_of_not_ge hb')]
      exact abs_lt.mpr ⟨by omega, by omega⟩

private theorem int_height {a b : ℤ} (h : |a| < |b|) : a.natAbs < b.natAbs := by
  have hh : (a.natAbs : ℤ) < (b.natAbs : ℤ) := by simpa only [Int.natCast_natAbs] using h
  exact_mod_cast hh

private theorem unit_classes_aux (n : ℕ) :
    ∀ g : Quad82, g.im.natAbs = n → g.norm.natAbs = 1 → InClasses eps82 eps82Inv g := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro g hgt hnorm
    have habs : |g.norm| = 1 := by
      have h := congrArg (fun t : ℕ => (t : ℤ)) hnorm
      simpa only [Int.natCast_natAbs, Nat.cast_one] using h
    by_cases hzero : g.im = 0
    · have hn : |g.re*g.re| = 1 := by simpa [Zsqrtd.norm_def,hzero] using habs
      rw [abs_of_nonneg (mul_self_nonneg g.re)] at hn
      have hp : (g.re-1)*(g.re+1) = 0 := by nlinarith
      rcases mul_eq_zero.mp hp with p | p
      · have ha : g.re = 1 := by omega
        refine ⟨1, Or.inl ?_⟩
        rw [one_pow]
        exact Zsqrtd.ext (by simpa using ha) (by simpa using hzero)
      · have ha : g.re = -1 := by omega
        have hg : g = -1 := Zsqrtd.ext (by simpa using ha) (by simpa using hzero)
        exact ⟨-1, Or.inl (hg.trans (by decide))⟩
    · have hn : -1 ≤ g.re*g.re-82*g.im*g.im ∧ g.re*g.re-82*g.im*g.im ≤ 1 := by
        simpa only [Zsqrtd.norm_def] using abs_le.mp (le_of_eq habs)
      rcases reduce_abs g.re g.im hzero hn with smaller | smaller
      · have small : (g*eps82Inv).im.natAbs < n := by
          rw [← hgt]
          apply int_height
          change |g.re*1+g.im*(-9)| < |g.im|
          rw [show g.re*1+g.im*(-9) = g.re-9*g.im by ring]
          exact smaller
        have hunit : (g*eps82Inv).norm.natAbs = 1 := by
          rw [Zsqrtd.norm_mul, Int.natAbs_mul, hnorm, one_mul]
          decide
        have h' := stepClasses eps82_mul_inv (ih _ small _ rfl hunit)
        simpa only [mul_assoc, mul_comm eps82Inv eps82, eps82_mul_inv, mul_one] using h'
      · have small : (g*eps82).im.natAbs < n := by
          rw [← hgt]
          apply int_height
          change |g.re*1+g.im*9| < |g.im|
          rw [show g.re*1+g.im*9 = g.re+9*g.im by ring]
          exact smaller
        have hunit : (g*eps82).norm.natAbs = 1 := by
          rw [Zsqrtd.norm_mul, Int.natAbs_mul, hnorm, one_mul]
          decide
        have h' := conjugate_step eps82_mul_inv (ih _ small _ rfl hunit)
        simpa only [mul_assoc, eps82_mul_inv, mul_one] using h'

/-- Norm-one-in-absolute-value integral units occupy three cube classes. -/
theorem quad_unit_cube_classes (g : Quad82) (hg : g.norm.natAbs = 1) :
    ∃ z : Quad82, g = z^3 ∨ g = z^3*eps82 ∨ g = z^3*eps82Inv :=
  unit_classes_aux _ g rfl hg

/-- Cancel an arbitrary integral unit from a cubic principal generator. -/
theorem cube_up_to_quadratic_unit (α w g : Quad82)
    (hg : g.norm.natAbs = 1) (hw : w^3 = α*g) :
    ∃ z : Quad82, α = z^3 ∨ α = z^3*eps82 ∨ α = z^3*eps82Inv := by
  obtain ⟨u, rfl⟩ := Zsqrtd.norm_eq_one_iff.mp hg
  have invh : (↑(u⁻¹) : Quad82).norm.natAbs = 1 :=
    Zsqrtd.norm_eq_one_iff.mpr (u⁻¹).isUnit
  have ha : α = w^3*(↑(u⁻¹) : Quad82) := by rw [hw, mul_assoc]; simp
  obtain ⟨v, hv | hv | hv⟩ := quad_unit_cube_classes _ invh
  · exact ⟨w*v, Or.inl (by rw [ha,hv,mul_pow])⟩
  · refine ⟨w*v, Or.inr (Or.inl ?_)⟩
    rw [ha,hv,mul_pow,mul_assoc]
  · refine ⟨w*v, Or.inr (Or.inr ?_)⟩
    rw [ha,hv,mul_pow,mul_assoc]

end Mordell82

namespace Mordell82

private abbrev Quad := Zsqrtd (82 : ℤ)

private theorem shrink_inequalities (h k : ℤ)
    (hn : |h^2-82*k^2| ≤ 729) (hk : 7 ≤ |k|) :
    8*|k| < |h| ∧ |h| < 10*|k| := by
  have hab := abs_le.mp hn
  have hk2 : 49 ≤ |k|^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hk) (show 0 ≤ |k|+7 by positivity)]
  constructor
  · by_contra! hh
    have hs := mul_nonneg (sub_nonneg.mpr hh)
      (show 0 ≤ 8*|k|+|h| by positivity)
    nlinarith [sq_abs h, sq_abs k]
  · by_contra! hh
    have hs := mul_nonneg (sub_nonneg.mpr hh)
      (show 0 ≤ |h|+10*|k| by positivity)
    nlinarith [sq_abs h, sq_abs k]

private theorem choose_small_imag (E : Quad)
    (hn : |E.norm| ≤ 729) (hk : 7 ≤ |E.im|) :
    ∃ u : Quad, u.norm = -1 ∧ |(E*u).im| < |E.im| := by
  have h0 : |E.re^2-82*E.im^2| ≤ 729 := by
    simpa only [Zsqrtd.norm_def,pow_two,mul_assoc] using hn
  obtain ⟨hl,hh⟩ := shrink_inequalities _ _ h0 hk
  have cases' : |E.re+9*E.im| < |E.im| ∨ |-E.re+9*E.im| < |E.im| := by
    rcases le_total 0 E.re with ha | ha <;> rcases le_total 0 E.im with hb | hb
    · rw [abs_of_nonneg ha, abs_of_nonneg hb] at hl hh
      right
      rw [abs_lt, abs_of_nonneg hb]
      omega
    · rw [abs_of_nonneg ha, abs_of_nonpos hb] at hl hh
      left
      rw [abs_lt, abs_of_nonpos hb]
      omega
    · rw [abs_of_nonpos ha, abs_of_nonneg hb] at hl hh
      left
      rw [abs_lt, abs_of_nonneg hb]
      omega
    · rw [abs_of_nonpos ha, abs_of_nonpos hb] at hl hh
      right
      rw [abs_lt, abs_of_nonpos hb]
      omega
  rcases cases' with hp | hm
  · refine ⟨⟨9,1⟩, by decide, ?_⟩
    simpa [Zsqrtd.im_mul,mul_comm] using hp
  · refine ⟨⟨9,-1⟩, by decide, ?_⟩
    simpa [Zsqrtd.im_mul,mul_comm] using hm

private theorem small_real_bound (h k : ℤ)
    (hn : |h^2-82*k^2| ≤ 729) (hk : |k| ≤ 6) : |h| ≤ 61 := by
  have hb := abs_le.mp hn
  have hk2 : |k|^2 ≤ 36 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hk) (show 0≤6+|k| by positivity)]
  by_contra! hh
  have hh' : 62 ≤ |h| := by omega
  nlinarith [mul_nonneg (sub_nonneg.mpr hh') (show 0≤|h|+62 by positivity), sq_abs h, sq_abs k]

private theorem norm_formula (E : Quad) :
    E.re^2-82*E.im^2 = E.norm := by rw [Zsqrtd.norm_def]; ring

private theorem box_coefficients (A b : ℤ) (E T : Quad)
    (he : E*(⟨b,1⟩ : Quad)^3=((A^3 : ℤ) : Quad)*T) :
    A^3 ∣ boxRe b E.re E.im ∧ A^3 ∣ boxIm b E.re E.im := by
  constructor
  · refine ⟨T.re, ?_⟩
    calc
      boxRe b E.re E.im = (E*(⟨b,1⟩ : Quad)^3).re := by
        simp [boxRe,pow_succ,Zsqrtd.re_mul,Zsqrtd.im_mul] <;> ring
      _ = A^3*T.re := by
        rw [he]
        simp only [Zsqrtd.re_mul, Zsqrtd.re_intCast, Zsqrtd.im_intCast, mul_zero, zero_mul, add_zero]
  · refine ⟨T.im, ?_⟩
    calc
      boxIm b E.re E.im = (E*(⟨b,1⟩ : Quad)^3).im := by
        simp [boxIm,pow_succ,Zsqrtd.re_mul,Zsqrtd.im_mul] <;> ring
      _ = A^3*T.im := by
        rw [he]
        simp only [Zsqrtd.im_mul, Zsqrtd.re_intCast, Zsqrtd.im_intCast, zero_mul, add_zero]

/-- Descent by the norm-minus-one units 9 ± √82 reduces every admissible
leading coefficient to the finite reduced-form box. -/
theorem small_norm_leading_unit (A b : ℤ) (hA : A ≠ 0) (h9 : |A| ≤ 9)
    (hb : 2*|b| ≤ |A|) (hd : A ∣ b^2-82) (E T : Zsqrtd (82 : ℤ))
    (hn : |E.norm| = |A^3|)
    (he : E*(⟨b,1⟩ : Zsqrtd (82 : ℤ))^3=((A^3 : ℤ) : Zsqrtd (82 : ℤ))*T) :
    A=1 ∨ A= -1 := by
  have h729 : |A^3| ≤ 729 := by
    rw [abs_pow]
    calc
      |A|^3 ≤ (9 : ℤ)^3 := by gcongr
      _ = _ := by norm_num
  suffices aux : ∀ n : ℕ, ∀ E T : Quad, E.im.natAbs=n → |E.norm|=|A^3| →
      E*(⟨b,1⟩ : Quad)^3=((A^3 : ℤ) : Quad)*T → A=1 ∨ A= -1 by
    exact aux E.im.natAbs E T rfl hn he
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro E T hn' heq hprod
    by_cases hk : |E.im| ≤ 6
    · have heqn : |E.re^2-82*E.im^2| = |A^3| := by rw [norm_formula,heq]
      obtain ⟨hr,hi⟩ := box_coefficients A b E T hprod
      exact reduced_form_box A b E.re E.im hA h9 hb hd hk
        (small_real_bound _ _ (heqn.le.trans h729) hk) heqn hr hi
    · obtain ⟨u,hu,hum⟩ := choose_small_imag E (heq.le.trans h729) (by omega)
      have hm : (E*u).im.natAbs < n := by
        rw [← hn']
        have hcast : (((E*u).im.natAbs : ℕ):ℤ) < ((E.im.natAbs:ℕ):ℤ) := by
          simpa only [Int.natCast_natAbs] using hum
        exact_mod_cast hcast
      apply ih (E*u).im.natAbs hm (E*u) (T*u) rfl
      · rw [Zsqrtd.norm_mul,hu,mul_neg_one,abs_neg,heq]
      · calc
          E*u*(⟨b,1⟩ : Quad)^3 = (E*(⟨b,1⟩ : Quad)^3)*u := by ac_rfl
          _ = ((A^3 : ℤ) : Quad)*(T*u) := by rw [hprod,mul_assoc]


end Mordell82

namespace Mordell82

private theorem cube_im (a b : ℤ) :
    ((⟨a, b⟩ : Zsqrtd 82) ^ 3).im = 3 * a ^ 2 * b + 82 * b ^ 3 := by
  simp only [pow_succ, pow_zero, one_mul, Zsqrtd.im_mul, Zsqrtd.re_mul] <;> ring

private theorem cube_re (a b : ℤ) :
    ((⟨a, b⟩ : Zsqrtd 82) ^ 3).re = a ^ 3 + 246 * a * b ^ 2 := by
  simp only [pow_succ, pow_zero, one_mul, Zsqrtd.im_mul, Zsqrtd.re_mul] <;> ring

theorem exclude_unit_cubes (x y : ℕ) (h : x ^ 2 = y ^ 3 + 82) (z : Zsqrtd (82 : ℤ))
    (hw : (⟨x, 1⟩ : Zsqrtd 82) = z ^ 3 ∨
      (⟨x, 1⟩ : Zsqrtd 82) = (⟨9, 1⟩ : Zsqrtd 82) * z ^ 3 ∨
      (⟨x, 1⟩ : Zsqrtd 82) = (⟨-9, 1⟩ : Zsqrtd 82) * z ^ 3) : False := by
  obtain ⟨a, b⟩ := z
  rcases hw with hw | hw | hw
  · have hi := congrArg (fun w : Zsqrtd 82 => w.im) hw
    exact unweighted_cube a b (by simpa only [cube_im] using hi.symm)
  · have hi := congrArg (fun w : Zsqrtd 82 => w.im) hw
    have hr := congrArg (fun w : Zsqrtd 82 => w.re) hw
    change (1 : ℤ) = _ at hi
    rw [Zsqrtd.im_mul, cube_im, cube_re] at hi
    have ht : thue (a + 9 * b) b = 1 := by
      rw [← positive_unit_coefficient]
      nlinarith only [hi]
    obtain ⟨hu, hv⟩ := thue_unique _ _ ht
    have ha : a = 1 := by omega
    have hx : (x : ℤ) = 9 := by
      simpa [Zsqrtd.re_mul, cube_re, cube_im, ha, hv] using hr
    have hx' : x = 9 := by exact_mod_cast hx
    subst x
    norm_num at h <;> omega
  · have hi := congrArg (fun w : Zsqrtd 82 => w.im) hw
    have hr := congrArg (fun w : Zsqrtd 82 => w.re) hw
    change (1 : ℤ) = _ at hi
    rw [Zsqrtd.im_mul, cube_im, cube_re] at hi
    have ht : thue (a - 9 * b) (-b) = 1 := by
      rw [← negative_unit_coefficient]
      nlinarith only [hi]
    obtain ⟨hu, hv⟩ := thue_unique _ _ ht
    have hb : b = 0 := by omega
    have ha : a = 1 := by omega
    have hx : (x : ℤ) = -9 := by
      simpa [Zsqrtd.re_mul, cube_re, cube_im, ha, hb] using hr
    omega

end Mordell82

open Mordell82

theorem OMA.solution : OMA.R_oeis_a075788_R1_H3_R1.H2 := by
  intro x y h
  have hyN : y ≠ 0 := by
    intro hz
    have hy8 := (residues x y h).2
    subst y
    exact (by decide : (0 : ZMod 8) ≠ 7) hy8
  have hy : (y : ℤ) ≠ 0 := by exact_mod_cast hyN
  have eqn : (x : ℤ)^2 - (y : ℤ)^3 = 82 := by
    have castEq : (x : ℤ)^2 = (y : ℤ)^3 + 82 := by exact_mod_cast h
    linarith
  obtain ⟨u,v,s,t,det,hpos,h9,hb,disc⟩ := Gauss.mordell_reduced_basis x y eqn
  let A := Gauss.value y x ((y : ℤ)^2) u v
  let b := Gauss.mixed y x ((y : ℤ)^2) u v s t
  let C := Gauss.value y x ((y : ℤ)^2) s t
  let E := QuadraticBridge.quotientCube x y u v
  let T := QuadraticBridge.quotientCube x y s t
  let w := QuadraticBridge.vec x y u v
  change 0 < |A| at hpos
  change |A| ≤ 9 at h9
  change 2 * |b| ≤ |A| at hb
  change b^2 - A*C = 82 at disc
  have hn : E.norm = A^3 := QuadraticBridge.quotient_norm x y u v hy eqn
  have hd : A ∣ b^2-82 := ⟨C, by linarith only [disc]⟩
  have lead := small_norm_leading_unit A b (abs_pos.mp hpos) h9 hb hd E T
    (congrArg abs hn) (QuadraticBridge.cubic_divisibility x y u v s t hy eqn det)
  have absOne : E.norm.natAbs = 1 := by
    rw [hn]
    rcases lead with hA | hA <;> rw [hA] <;> decide
  obtain ⟨z, hz⟩ := cube_up_to_quadratic_unit (QuadraticBridge.alpha x) w E absOne
    (QuadraticBridge.cube_identity x y u v eqn)
  apply exclude_unit_cubes x y h z
  rcases hz with hz | hz | hz
  · exact Or.inl hz
  · exact Or.inr (Or.inl (hz.trans (mul_comm _ _)))
  · exact Or.inr (Or.inr (hz.trans (mul_comm _ _)))
